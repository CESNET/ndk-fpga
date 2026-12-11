#!/bin/sh
#
# Installs the Python packages for tests/ci/pycodestyle.sh from PyPI.

set -e

# The GitLab CI sets an extra package index, which is not available on GitHub.
unset UV_EXTRA_INDEX_URL

pip install uv
uv pip install --system -r python/ofm/pyproject.toml --extra test --override tests/ci/pycodestyle_overrides.txt

# PyPI provides nfb only as source code. mypy needs only its Python files with type hints.
NFB_DIR=$(mktemp -d)
pip download --no-deps --no-binary nfb --dest "$NFB_DIR" nfb
tar -xzf "$NFB_DIR"/nfb-*.tar.gz -C "$NFB_DIR"
cp -r "$NFB_DIR"/nfb-*/nfb "$(python3 -c 'import sysconfig; print(sysconfig.get_paths()["purelib"])')"

mypy python/ofm --config-file=python/ofm/pyproject.toml --install-types --non-interactive
