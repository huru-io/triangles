import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest
import zlib

ROOT = Path(__file__).resolve().parents[1]
NAME = b"Example Research Group"


class LeakGateTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.repo = Path(folder.name)
        self.git("init", "-q")
        (self.repo / ".leak-denylist").write_text("")
        self.commit("Initial rules")

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=Tester", "-c",
                        "user.email=test@example.org", *args], cwd=self.repo, check=True)

    def commit(self, message="Update"):
        self.git("add", ".")
        self.git("commit", "-qm", message, "--allow-empty")

    def check_gate(self, location, pattern=NAME):
        env = dict(os.environ, PRIVATE_DENYLIST=pattern.decode())
        result = subprocess.run([sys.executable, ROOT / ".github/leak_gate.py"],
                                cwd=self.repo, env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, int(bool(location)), result.stderr + result.stdout)
        if location:
            self.assertIn(location, result.stdout)
            self.assertIn("private pattern #1", result.stdout)
            self.assertNotIn(pattern.decode(), result.stdout)

    def test_text(self):
        (self.repo / "notes.txt").write_bytes(NAME)
        self.commit()
        self.check_gate("notes.txt:")

    def test_deleted_text(self):
        path = self.repo / "old.txt"
        path.write_bytes(NAME)
        self.commit()
        path.unlink()
        self.commit()
        self.check_gate("history(blob ")

    def test_message(self):
        self.commit(NAME.decode())
        self.check_gate("history(messages)")

    def test_deleted_exif(self):
        # Little-endian TIFF with a single Artist entry pointing past the IFD.
        artist = NAME + b"\0"
        exif = (b"Exif\0\0II*\0\x08\0\0\0\x01\0" +
                struct.pack("<HHIII", 315, 2, len(artist), 26, 0) + artist)
        jpeg = b"\xff\xd8\xff\xd9"
        path = self.repo / "photo.jpg"
        path.write_bytes(jpeg[:2] + b"\xff\xe1" + struct.pack(">H", len(exif) + 2) + exif + jpeg[2:])
        self.commit()
        path.unlink()
        self.commit()
        self.check_gate("history(blob ")

    def test_png_text(self):
        def chunk(kind, data):
            return (struct.pack(">I", len(data)) + kind + data +
                    struct.pack(">I", zlib.crc32(kind + data)))

        (self.repo / "image.png").write_bytes(
            b"\x89PNG\r\n\x1a\n" +
            chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 0, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(b"\0\0")) +
            chunk(b"tEXt", b"Author\0" + NAME) + chunk(b"IEND", b""))
        self.commit()
        self.check_gate("image.png:")

    def test_short_binary_noise_and_short_text(self):
        (self.repo / "sample").write_bytes(b"\0\xffxyz\x80")
        self.commit()
        self.check_gate(None, b"xyz")
        (self.repo / "sample").write_bytes(b"xyz")
        self.commit()
        self.check_gate("history(blob ", b"xyz")

    def test_current_path(self):
        folder = self.repo / NAME.decode()
        folder.mkdir()
        (folder / "notes.txt").write_bytes(b"First line\n" + NAME)
        self.commit()
        # .leak-denylist is file 1. Both the path and the contents match.
        self.check_gate("::error::path of file 2:1:")
        self.check_gate("::error::file 2:2:")

    def test_text_only_in_merge(self):
        self.git("switch", "-qc", "side")
        self.commit("Side")
        self.git("switch", "-q", "-")
        self.commit("Main")
        self.git("merge", "-q", "--no-commit", "--no-ff", "side")
        path = self.repo / "merged.txt"
        path.write_bytes(NAME)
        self.commit("Merge")
        path.unlink()
        self.commit()
        self.check_gate("history(blob ")


if __name__ == "__main__":
    unittest.main()
