# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Self-contained hermetic verification script for erdos-szekeres-33. | Sections 1, 3, 4, 5 | 5 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Copies with changes

Programs supplied with changes:

- `compute.py`: a copy; the opening comment says which steps rest on mathematics outside the script and what the visibility check covers, and a comment explains the number 128; no line of code differs. SHA-256 of the original: `5a7aa031ee48d25308b6db1c6daaa48cbc79fc4ffcf389a09fca6a48ae3ae0b3`; of this copy: `b917cc15adaf7492f76e8c959480031c28d2291ef151d8e254e6def5effbc16a`.

These files belong to the edition 2027-01-01-v4 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-01-v6 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `032f2ef5bcf2c846bd9e96e4fd341c0c68843094f5014caee162f9dcf4f0c2ae`; of this copy: `5f8b19e9b86a97cb02f18d4b9d04f138efde3852ba110e9a281bff32ddb10e58`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
