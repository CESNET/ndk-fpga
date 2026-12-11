#!/bin/bash
#
# Checks the code style of the VHDL files in the selected folders with VSG.

PATHS=("apps" "core" "comp/axis_tools" "comp/base" "comp/dma" "comp/mem_tools" "comp/mfb_tools" "comp/mvb_tools" "comp/mi_tools" "comp/nic" "comp/pcie" "comp/tsu")

readarray -d '' VHDL_FILES < <(find "${PATHS[@]}" -name "*.vhd" -print0)
vsg -of syntastic --all_phases -c tests/ci/vsg_config.yaml -f "${VHDL_FILES[@]}"
