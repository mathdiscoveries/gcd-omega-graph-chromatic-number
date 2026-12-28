# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic computation of every computed number in the manuscript. | Sections 3, 4, 7 | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.

These files belong to the edition 2026-12-28-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-snapshot/GcdOmegaGraphChromaticNumber/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `f173393fbb93c996c86e5adddddaaa4b8790ab7de15a404c08842bb642ab2028`; of this copy: `753f6c6f62260848e87b1531221c91c3dad583f1280a5039774b210be261322b`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `48a2159f47931276e830ec84149d13570e59e504ac33571a39bb99b7f97fbf59`; of this copy: `0d97f3179d54a3a6beab0c82a7663c4a4305a94442561c2625b96d39b3917836`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `7b0cd9684f36b88d2618c0ef064ad186e8e902d85b8e5eaf1f77328730bb61b3`; of this copy: `753f6c6f62260848e87b1531221c91c3dad583f1280a5039774b210be261322b`.
