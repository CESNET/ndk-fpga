# Contributing to NDK-FPGA

The main repository of NDK-FPGA is on the internal GitLab of CESNET.
[github.com/CESNET/ndk-fpga](https://github.com/CESNET/ndk-fpga) is its public mirror.
External contributors use GitHub. CESNET developers use GitLab, and the same rules apply to them.

## Reporting issues

Report issues in the FPGA firmware and in this repository in
[GitHub Issues of NDK-FPGA](https://github.com/CESNET/ndk-fpga/issues).
Report issues in the Linux driver and the SW tools in
[GitHub Issues of NDK-SW](https://github.com/CESNET/ndk-sw/issues).

## Pull requests

1. Create a branch from `devel`.
2. Open a pull request (PR) to `devel`. PRs to `release` are not accepted.
   The `release` branch contains only the released versions.
3. GitHub Actions check the code style and the commit messages of the PR.
   Fix all reported errors in the PR.
4. A maintainer reviews the PR on GitHub. Push your fixes to the same PR branch.
5. After the approval, the maintainer copies the PR to the internal GitLab.
   The internal CI runs the simulations, the synthesis and the hardware tests.
   The maintainer writes the results to the PR.
6. The maintainer merges the PR in GitLab.
   GitHub marks the PR as merged when the mirror is updated.

Keep a PR small: one feature or one fix per PR.
Split a large feature into several PRs that can be reviewed one by one.
Do not change your commits after the approval.
GitHub marks the PR as merged only when the commit hashes do not change.

## Commit messages

Commit messages follow [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/).
The commitlint check uses the `@commitlint/config-conventional` rules.

- Write in English.
- Write the subject as `type(scope): summary`.
  The scope is usually the name of the component.
- Write the summary in the imperative, in lower case and without a final period.
  Keep it at most 72 characters long.
- The body is optional. It says why the change is needed and what the commit does.
- Put one logical change into one commit.

Examples:

```
fix(pcie): drive sop_ptr in CQ AXI2MFB no-straddling variants
feat(pcie-core): add PCIE_LTSSM output with the LTSSM state of R-Tile
```

## PR description

The description has three parts:

1. What the PR changes and why, in at most three sentences.
2. For a larger change, one diagram of the changed parts with a short legend.
3. How you tested the change: which tests and which configurations.

## Checks

The CI runs the checks below on every PR. They check the code style and the commit messages only.
They do not check the function of the code.
Run them before you open the PR.

| Check | What it checks | Local command |
|---|---|---|
| editorconfig | Line endings, trailing spaces, final newline | `editorconfig-checker` |
| shebang | Shebang and executable mode of Python scripts | `tests/ci/shebang_check.sh` |
| pycodestyle | Python code style (flake8) and types (mypy) | `tests/ci/pycodestyle.sh` |
| commitlint | Commit messages | `tests/ci/commitlint.sh origin/devel HEAD` |
| vhdlcodestyle | VHDL code style (VSG with `tests/ci/vsg_config.yaml`) | `tests/ci/vsg_check.sh` |
| veriblelint | SystemVerilog code style (Verible) | `python3 tests/verible/verible_runner.py` |

Install VSG with `pip install -r tests/ci/requirements.txt`.
The other install commands are in `.github/workflows/check.yml`.

## New or changed components

- Describe the source files and the subcomponents in the `Modules.tcl` of the component.
  See `build/readme.rst`.
- Document the component in its `readme.rst`.
  The documentation is built with Sphinx and [sphinx-vhdl](https://github.com/CESNET/sphinx-vhdl).
- Add or update the verification of the component in cocotb or UVM.
  See `doc/source/basic_cocotb_test.rst`, `doc/source/cocotbext.rst` and `doc/source/ver.rst`.
- Follow the VHDL style that VSG checks with `tests/ci/vsg_config.yaml`.
  VSG does not check some older folders, for example `comp/fl_tools` and `comp/debug`.
  The code in these folders can use an older style. Do not copy it.

## CHANGELOG and UPGRADE

- When users can notice the change, add one line to `CHANGELOG.md` under `[Unreleased]`.
  Use the section `Added`, `Changed`, `Removed` or `Fixed`, and the format `- area: Sentence.`
  The area is for example `build`, `cards`, `cocotb`, `comp`, `core` or `dma`.
- When the change breaks existing projects, describe it in `UPGRADE.md` in the first section.
  Write what changed and how to migrate.

## License

NDK-FPGA uses the BSD 3-Clause License (see `LICENSE`).
Your contributions are under the same license.

Start every new source file with a header that contains the SPDX license identifier.
Use the comment style of the language, for example in VHDL:

```vhdl
-- fifox.vhd: Universal FIFO memory
-- Copyright (C) <year> <copyright holder>
-- Author(s): <name> <e-mail>
--
-- SPDX-License-Identifier: BSD-3-Clause
```

Code taken from other sources can be added only with the approval of a maintainer.
Keep the original license header of such code.
Add the code to the list "Modules/files taken from other sources" in `README.md`.

## For maintainers: taking over a PR

Copy the approved PR to a GitLab branch and open a merge request (MR) to `devel`:

```
git fetch https://github.com/CESNET/ndk-fpga.git pull/<N>/head:github-pr-<N>
git push origin github-pr-<N>
glab mr create --source-branch github-pr-<N> --target-branch devel \
    --description "Taken over from https://github.com/CESNET/ndk-fpga/pull/<N>"
```

Merge the MR with a merge commit, without squash and without rebase.
GitHub then marks the PR as merged after the next mirror update.
Sometimes you must change the commits before the merge, for example to resolve a conflict.
The commit hashes then differ from the PR, and GitHub does not mark the PR as merged.
Close such a PR by hand and add a link to the merged commits.
