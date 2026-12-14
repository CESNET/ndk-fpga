# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project uses [Calendar Versioning](https://calver.org/) (YYYY.MM.MICRO).
[Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) format is required for commit messages.

## [Unreleased]

### Added
- python: Added GlsStream.gen_seek_channel() to set the channel of the next frame of the MFB generator.

### Fixed
- comp: Fixed MFB_GENERATOR_MI32 sending the MAC addresses written by the software reversed and putting the low bits of the masked source IP address in its first byte; the MAC and source IP mask registers hold the address as a number now, its most significant byte first on the wire (DevTree version 4).
- python: Fixed MfbGenerator sending the MAC addresses reversed with generators older than version 4.

## [2026.12.0] - 2026-12-11

### Added
- app: Added the DRAM Packet Capture application for the N6010 card, which stores network packets in DDR memory before DMA.
- build: Added SYNTH_FLAGS(IP_REPO_PATHS) to set custom IP repositories for Vivado block designs.
- build: Added SYNTH_FLAGS(BITSTREAM) = COMBINE_DBMC to combine the Vivado PDI file with the DBMC ELF file (Alveo V80).
- build: Added Tcl procedures that show decoded MFB and MVB buses in the Questa wave window.
- cards: Added HBM2E support on FB2CDG1 card.
- cards: Added the PCIe LTSSM state to the BMC on FB2CDG1 card.
- ci: Added GitHub Actions that run the code style and commit message checks of the GitLab CI on pull requests.
- cocotb: Added the SAXISDriver, SAXISMonitor and SAXISProtocolChecker for Segmented AXI-Stream to cocotbext.
- cocotb: Added support for alternative signal names to MvbBus in cocotbext.
- cocotb: Added an experimental packet parser that uses Wireshark (pyshark) to cocotbext.
- comp: Added converter AXI4LITE2MI for conversion from AXI4-Lite to MI.
- comp: Added PS access controller VERSAL_PS_CTRL for Versal FPGAs.
- comp: Added generic ITEM_WIDTH to AXIS_PIPE for TKEEP of non-byte items.
- comp: Added AXIS_ETH_PARSER_GEN with a configurable list of protocols, optional register stages and parsing of QinQ, MPLS, IPv6 and IPv6 extension headers.
- comp: Added AXIS_SLR_CROSSING for AXI-Stream paths between super logic regions.
- comp: Added RX_MAC_LITE_ADAPTER_SAXIS and TX_MAC_LITE_ADAPTER_SAXIS for the Segmented AXI-Stream interface of DCMAC.
- comp: Added generics STORED_EOF_EN and PKT_SIZE_MAX to MFB_MERGER_GEN; with STORED_EOF_EN, an input joins the arbitration only when its whole frame is in the input FIFO.
- comp: Added generics IN_FIFO_DEPTH and STORED_EOF_EN to MFB_MERGER_SIMPLE_GEN; with STORED_EOF_EN, the merger starts a packet only when its end is in the input FIFO.
- comp: Added per-packet source IP flows to the MFB generator (flow control register 0x2C, DevTree version 3).
- comp: Added generic HIP_CPL_UNITS to PTC to send a read request only when its response fits in the completion buffer of the PCIe Hard IP; TELEM_PTC_BRAKE(3) shows when this stops the reads.
- core: Added support for the Versal CPM5 PCIe endpoint (Gen3x16, Gen4x16, Gen5x8x8).
- core: Added HBM2E NoC IP templates.
- core: Added an IP template for the H-Tile PCIe IP.
- core: Added the 300 MHz user clock and its reset to MISC_OUT of FPGA_COMMON (see UPGRADE.md).
- core: Added an assert that stops the elaboration on an unsupported R-Tile mode of PCIE_CORE.
- core: Added output PCIE_LTSSM with the LTSSM state of the R-Tile PCIe Hard IP to PCIE_CORE, PCIE and FPGA_COMMON; other PCIe cores output 0.
- docs: Added CONTRIBUTING.md with the rules for contributions and the process for GitHub pull requests.
- python: Added measure() and summarize() to the PCIe telemetry module.
- sw: Added the swloop mode, the bit-reversed channel option and the PCIe telemetry option to the GLS scripts.
- uvm: Added Versal CPM5 512b and 1024b interfaces to the PCIE_AXI agent and Versal combinations to the PCIE_MOD UVM verification.
- uvm: Added the ndk_array_cmp_wildcard macro to compare unpacked arrays with wildcards.

### Changed
- build: Changed the required Quartus Prime Pro version to 26.1.
- cards: Changed HBM clock to 300 MHz with a reset controller on N5014 card.
- cards: Raised Quartus placement effort on N5014 card.
- cards: Changed the P-Tile PCIe user clock on N6010 and IA-420F cards to 500 MHz; with DMA Calypte it stays at 400 MHz.
- cards: Changed PD-FALCON card to generate the H-Tile PCIe IP from Tcl, so the first build needs no manual steps.
- ci: Changed the pycodestyle job to install the Python packages only from PyPI, the same way on GitLab and GitHub.
- comp: Changed FREQUENCY_METER to register the reset of each measured clock domain.
- comp: Changed AXIS_ETH_PARSER to select all bytes of a header with one multiplexer to reduce the logic and shorten the critical path.
- comp: Changed PTC to start two PCIe transactions in one MFB word on R-Tile.
- comp: Changed the PTC Header-Data Merger to shorten its critical path and added a TX FIFO to its output.
- comp: Changed MFB_CHECKSUM_L4 to use a deeper pseudoheader FIFO, so it keeps full throughput with 32 items per region.
- comp: Changed CROSSBARX with USE_CLK2 to remove the reset from the CLK2 data path and to add multicycle constraints; RESET must now stay active for a minimum time (see UPGRADE.md).
- core: Moved the PCIe adapter, reset, configuration and Device Tree blocks of the AMD PCIE_CORE into axi_common_i (see UPGRADE.md).
- core: Changed the DMA Calypte wrapper to give the test core and the PCIe MFB pipes their own copies of the reset.
- core: Changed the DMA Calypte wrapper to include the DMA test core only when DMA_DEBUG_ENABLE is set.
- core: Changed network_mod_logic to remove the input FIFOs of the RX MFB merger, because each RX_MAC_LITE already has a buffer.
- dma: Changed DMA_CALYPTE to give each of its blocks its own copy of the reset.
- dma: Changed TX_DMA_CALYPTE to store the frame pointer of Peer-to-Peer DMA headers in bytes, which shortens the read path of the header FIFO.
- dma: Changed TX_DMA_CALYPTE to read the DMA headers through two prefetch registers, which removes the header FIFO memory from the read address path of the transaction buffer.
- dma: Changed DMA Medusa to use a larger RX input buffer, so frames up to 16383 B keep full throughput.
- sw: Renamed dma_throughput_sweep.py to gls_throughput_sweep.py; it now also measures traffic over the Ethernet loopback.
- sw: Changed the GLS scripts to run the NDP tools with -P and -I 0; the --ndp_sleep option restores the old mode.
- uvm: Changed MVB RX sequences to randomly drop SRC_RDY while DST_RDY is low; the previous behavior can be selected by `src_rdy_rule = MVB_SRC_RDY_STRICT` in the logic_vector_mvb sequence config and `SRC_RDY_STRICT` parameter of `mvb_property`.
- uvm: Changed MFB RX sequences to randomly drop SRC_RDY while DST_RDY is low; the previous behavior can be selected by `src_rdy_rule = MFB_SRC_RDY_STRICT` in the logic_vector_array_mfb sequence config and `SRC_RDY_STRICT` parameter of `mfb_property`. `set_pcie()` selects `MFB_SRC_RDY_STRICT`, because PCIe streams do not allow gaps inside a frame.
- ver: Changed legacy `MvbDriver` and `MfbDriver` to randomly drop SRC_RDY while DST_RDY is low; the previous behavior can be selected by `srcRdyRule = MVB_SRC_RDY_STRICT` / `MFB_SRC_RDY_STRICT`.

### Removed
- comp: Removed FRAME_PACKER component (see UPGRADE.md).
- comp: Removed AXIS_ETH_PARSER_UNIT and the slv conversion functions of extracted headers from the AXIS_ETH_PARSER package.

### Fixed
- build: Fixed the nvc-sim target ignoring the GENERICS variable.
- build: Fixed Quartus builds reusing a generated IP after its parameters changed (for example another DMA_TYPE).
- build: Fixed multi_ver and multi_synth passing when a combination could not be created, and parameters leaking between combinations.
- cards: Fixed DDR_PORTS derivation from MEM_PORTS on N5014 card.
- cards: Fixed builds of Intel cards in Quartus 26.1: added missing pin locations and I/O standards on N6010, N5014, IA-420F, IA-440i, IA-860m, FB2CDG1, DK-DEV-1SDX-P and PD-FALCON cards.
- cards: Fixed the PCIE_PERST_N pin assignment on FB2CDG1 card, which stopped the Quartus 26.1 fitter.
- cards: Fixed A2700 card rejecting its default 1xGen5x16 PCIe configuration.
- cards: Fixed failing timing on FB2CDG1 card by adding F-Tile clock groups for all Ethernet modes.
- cocotb: Fixed a write of a whole vector being lost when the bits of the vector are written in the same time step in SignalProxy of cocotbext.
- cocotb: Fixed SignalProxy of cocotbext writing the whole array instead of the selected element and failing on array signals without array_idx.
- cocotb: Fixed edge triggers of cocotbext failing on undriven signals and blocking other triggers on the same signal.
- cocotb: Fixed MVB and MFB buses of cocotbext overwriting each other's transfer function.
- cocotb: Fixed the loss of the first word of a ModularBusDriver that starts in a time step with a rising edge of another clock in cocotbext.
- cocotb: Fixed bus signals of drivers with the same bus name in different hierarchy instances resolving to the first instance.
- cocotb: Fixed MFBDriver not following the rate of EthernetRateLimiter and ItemRateLimiter.
- cocotb: Fixed MFBDriver in cocotbext setting SRC_RDY in words without frame data.
- cocotb: Fixed the order of custom byte enable bits in align_request of cocotbext.
- comp: Fixed CNT_MULTI_MEMX adding a pending increment to another channel's value when a reset was requested without a read.
- comp: Fixed the simulation of MFB_TRANSFORMER failing on a frame when META_WIDTH is 0.
- comp: Fixed AXIS_ETH_PARSER reading the TCP NS flag from the data offset field.
- comp: Fixed AXIS_ETH_PARSER returning headers of other packets after a packet whose header offset was after the packet end.
- comp: Fixed AXIS_ETH_PARSER reporting a header cut by the end of the packet as valid.
- comp: Fixed AXIS_MERGER inferring a latch, which could stop all streams until the next packet of the selected stream.
- comp: Fixed MVB_MERGE_STREAMS_ORDERED comparing invalid SEL VLD with already read items when SEL SRC_RDY fell before the word was accepted.
- comp: Fixed data duplication in MFB_FORK (register version) when RX_SRC_RDY fell or RX data changed while RX_DST_RDY was not set.
- comp: Fixed data duplication in MVB_SPLIT when RX_SRC_RDY fell while RX_DST_RDY was not set.
- comp: Fixed corrupted frames in MFB2AXI (REGIONS = 1, REGION_SIZE > 1, without input PIPE) when RX_SRC_RDY fell or RX data changed while RX_DST_RDY was not set.
- comp: Fixed MFB_CHECKSUM_L3L4 reporting correct packets as bad when the L4 checksum sum is 0x0000.
- comp: Fixed MFB_CHECKSUM_L3L4 replacing the L4 checksum 0x0000 by 0xFFFF for other protocols than UDP.
- comp: Fixed MFB_PACKET_DELAYER dropping packets when more regions held a start of packet.
- comp: Fixed MFB_FRAME_MASKER not marking a frame as whole when it starts and ends in the same block.
- comp: Fixed a deadlock between the outputs of MFB_SWITCH_SIMPLE.
- comp: Fixed PCIE_MFB2AVST not following the R-Tile TX ready rules (new generic READY_LATENCY).
- comp: Fixed PCIE_CQ_AXI2MFB setting the first and last DW byte enables of all MI requests to zero on UltraScale+ and Versal 512b without straddling.
- core: Fixed TX path getting stuck and RX receiving errored frames in E-Tile 10G/25G network module after the TX PLL lock loss of the clock master channel (e.g. PMA loopback switching on channel 0).
- core: Fixed Device Tree generation and MI access of the second PCIe endpoint with PCIE_CORE_DEBUG_ENABLE.
- core: Fixed a deadlock between the mergers of APP_BIFLOW_SIMPLE with more input and output streams.
- core: Fixed R-Tile PCIe IP generation in Quartus 26.1, which needs a new parameter to enable CII.
- uvm: Fixed tuser positions of the 256b CQ last_be and of the is_sop/is_eop pointers without straddling in the PCIE_AXI agent.
- uvm: Fixed the UVM nfb_driver hanging on the LockSession call of nfb-framework 6.32 and newer.
- uvm: Fixed the app_uvm scoreboard reporting success when a comparator found a mismatch.
- uvm: Fixed the PCIE_AVST monitor reporting an error for a TLP after a region without VALID.

## [2026.9.0] - 2026-09-30

### Added
- build: Added support for loading a custom SignalTap (.stp) file in Quartus builds.
- build: Added SYNTH_FLAGS(POWER_ANALYSIS_EN) to toggle power analysis.
- build: Added optional -pkg argument to VhdlPkgGen.tcl.
- build: Added results summary table and per-test XML backup to multi_ver.
- build: Added -t option to select specific cocotb testcase in multi_ver.
- build: Added support for passing cocotb test parameters via __cocotb_params__ in multi_ver.
- build: Added support for NVC simulator in cocotb multiver script.
- cards: Added support for 2xGen5x16 PCIe configuration on the AGI-FH400G card.
- cards: Added HBM port capacity and base address offset configuration on Alveo U55C and N5014 cards.
- ci: Replaced GitLab runner with local repo-wide Verible lint runner.
- ci: Added check for correct Python shebang and executable mode.
- cocotb: Introduced ModularBusDriver as a replacement for the deprecated BusDriver.
- cocotb: Implemented ModularBusDriver-based MFB, MVB and AXI4-Stream drivers in cocotbext.
- cocotb: Added Avalon-MM drivers, transactions and configuration to cocotbext.
- cocotb: Added configurable verbosity to the PCIe Requester in cocotbext.
- cocotb: Added flag for code coverage capture.
- comp: Added MFB and MVB VHDL packages with bus configuration types.
- comp: Introduced MFB_COMPACTOR module.
- comp: Introduced MFB_GET_LAST_ITEMS module.
- comp: Introduced MFB_MERGER_GEN and rebuilt MFB_MERGER on it.
- comp: Introduced MFB_SPLITTER_GEN and rebuilt MFB_SPLITTER on it.
- comp: Added support for cut offset to MFB_CUTTER.
- comp: Introduced MVB-to-AXIS converter and MVB_SERIALIZER modules.
- comp: Added a simple version of MVB_MERGE_STREAMS_ORDERED.
- comp: Introduced AXIS_PACKET_EXTENDER module with extend-at-start/end option.
- comp: Introduced AXI_PIPE module for pipelining the AXI4 bus.
- comp: Introduced AVMM_PIPE module for pipelining the Avalon-MM bus.
- comp: Introduced AXI2AVMM_DDR_BRIDGE module with cocotb verification.
- comp: Introduced AXI_VECTOR2PACKET module with UVM verification.
- comp: Introduced PCIE_TELEMETRY_MI module exposing PCIe telemetry to the MI address space.
- comp: Added fake packet generator variant to PCIe Packet Reader.
- comp: Added programmable in-order response mode to PCIe Packet Reader.
- comp: Exported PTC telemetry signals reporting why a DMA stream is stopped.
- comp: Introduced f-tile reset sequence controller in network_mod.
- comp: Added PCASD/PCARX hash functions (VHDL, Python implementation and evaluation scripts).
- core: Added dma_bus_pack package with dma_route mechanism and propagated it to PTC, PCIe and DMA module.
- core: Added DMA bus to the application core.
- core: Added support for propagation of negotiated PCIe MPS/MRRS values into PTC and DMA Medusa.
- core: Added 512-item MFB_FIFOX on the PCIe CQ input of the DMA Calypte wrapper to absorb bursts of posted writes carrying TX packet data into the DMA-BAR window.
- core: Added HBM_MODULES and HBM_DATA_WIDTH parameters; HBM components are skipped on cards without HBM.
- docs: Added UPGRADE.md with migration instructions for breaking changes.
- docs: Added AGENTS.md signpost and AI-agent skills (ndk-cocotb-ver, vhdl-lint).
- python: Added nfb-pcie-telemetry tool.
- sw: Added automated DMA throughput sweep script for gls_mod.
- sw: Added read-only and write-only speed tests and a command-line tester geometry setting to the hbm_tester tool.

### Changed
- build: Split combo_user_const into multiple packages; introduced ndk_app_pkg.
- build: Set random Quartus fitter SEED by default.
- build: Raised the default Quartus optimization effort level.
- cards: Changed the default PCIe configuration to non-bifurcated Gen5 x16 on IA-440i, IA-860m, AGI-FH400G, FB2CDG1 and A2700 cards (bifurcated modes remain available via PCIE_CONF).
- ci: Updated Verible and fixed all its style violations in UVM SystemVerilog files.
- cocotb: Migrated all cocotb tests and cocotbext to cocotb 2.0 (removed 1.9.2 compatibility).
- cocotb: Reimplemented MVB/MFB/AXI drivers and monitors using Serializable transactions with packed data fields.
- cocotb: Run the top-level simulation with BMC disabled by default (BMC_ENABLE=0).
- comp: Optimized PTC tag manager.
- comp: Compacted PTC DOWN completions on write instead of on FIFO read.
- comp: Rebuilt hierarchical MFB_MERGER and MFB_SPLITTER on single-stage flat implementations.
- comp: Merged MFB_MERGER_SIMPLE inputs with one round-robin arbiter.
- comp: FRAME_PACKER now requires SPKT_SIZE_MIN + MFB word size <= USR_RX_PKT_SIZE_MAX (checked by an assert).
- comp: Extended the HBM tester with support for multiple modules and a 512-bit data bus.
- comp: Upgraded AXIS_FRAME_FRACTURER to perform multiple breaks per word and added an optional input register.
- comp: Added support for multiple breaks per word in the PPW Pkt Breaker.
- docs: Reworked supported cards overview and getting-started info in README.
- python: Moved pynfb/libnfb-ext dependencies to PyPi.

### Removed
- cocotb: Removed backward compatibility with cocotb 1.9.2.
- core: Removed AUTO_ASSIGN_TAGS=false mode from the PCIe tag manager.
- core: Removed obsolete ID_PROJECT_TEXT constant.

### Fixed
- cards: Returned the R-Tile PCIe Gen5x16 hard IP frequency back to 500 MHz.
- cards: Run R-Tile PCIe Gen4 x16 hard IP at 400 MHz when using DMA Calypte.
- cards: Fixed DMA_ENDPOINTS value on IA-420f card for DMA Calypte compatibility.
- ci: Fixed false-positive failure emails in app-minimal-test.
- ci: Fixed cocotb multi-ver runs in Jenkins; combinations already covered by an existing multiver are skipped.
- cocotb: Fixed credit type order and TLP credit checks in the PCIe creditor in cocotbext.
- cocotb: Fixed sourcing of cocotb_test_sig.fdo at level 0 and the deprecated COCOTB_MODULE variable in simulation script.
- cocotb: Fixed simulator freeze on exception in cocotbext NFB bridge tasks by propagating CancelledError across libnfb threads and ensuring safe teardown.
- comp: Fixed writes to unaligned addresses in PCIe Packet Writer by extending packets with Invalid Bytes.
- comp: Fixed logic loop on RX DST_RDY in PPW Page Break Planner.
- comp: Fixed address collisions with NP LUTRAM in PCIe Packet Reader.
- comp: Replaced Quartus-incorrect masking logic in PCIe Packet Reader.
- comp: Fixed lost SOFs, stuck packets and a timeout race in the FRAME_PACKER timeout logic.
- comp: Fixed FRAME_PACKER SuperPackets exceeding USR_RX_PKT_SIZE_MAX and lost or wrong SuperPacket lengths.
- comp: Fixed silent loss of FRAME_PACKER SuperPacket headers when TX MVB is stalled.
- comp: Fixed data duplication in MVB_FORK when RX_DATA changed while RX_DST_RDY was not set.
- comp: Fixed F-tile reset FSM and kept E-tile RX path in reset until RX PLL lock.
- comp: Rejected ITEMS > 8192 in Xilinx BRAM FIFOs instead of silently clamping.
- dma: Fixed header insertor shift advance in DMA Calypte for long packets.
- dma: Fixed DMA_ENDPOINTS interpretation (total, not per-PCIE_ENDPOINT) in PCIE_MOD.
- dma: Fixed DMA Calypte starting PCIe RQ transactions outside the first MFB region on Intel devices.
- dma: Fixed PCIe header offset in EOF_POS on Intel devices in DMA Calypte.
- python: Fixed swallowed exceptions in rate_limiter, timestamp_limiter and speed_meter constructors.

## [2026.6.0] - 2026-06-03

### Added
- build: Added support for Versal chips.
- build: Added targets.tcl source to Shared.tcl.
- ci: Improved app-minimal-test result processing and notification.
- cocotb: Added item counter to MFB driver.
- cocotb: Added support for driver in throughput Probe.
- cocotb: Enabled drivers to use throughput probe interfaces.
- cocotb: Added input throughput probe to MFB FIFOX test.
- cocotb: Improved MVB monitor transaction creation.
- comp: Introduced AXIS_ETH_PARSER module.
- comp: Introduced AXIS_HEAD_TRIMMER module.
- comp: Introduced AXIS_TAIL_TRIMMER module.
- comp: Introduced AXIS_PACKET_CONCATENATOR module.
- comp: Introduced AXIS_PACKET_EDITOR module.
- comp: Introduced AXIS_PIPE module.
- comp: Introduced AXIS_DISCARD module.
- comp: Introduced AXIS_PACKET_LEN module.
- comp: Added conditional concatenation feature to AXIS_PACKET_CONCATENATOR.
- comp: Introduced FIFOX_MULTI_ARCH generic parameter for fifox_multi component.
- comp: Added barrel_shifter_gen to Modules.tcl.
- comp: Introduced PCIe Packet Reader.
- comp: Introduced PCIe Packet Writer with direct RX AXI-Stream interface.
- comp: Added metadata propagation to PCIe Packet Writer Instruction Generator.
- comp: Upgraded slv_array_ser function in type_pack to handle arrays with non-zero index.
- comp: Added pkt_length overflow protection to MFB_CHECKSUM_L3L4.
- comp: Added FIFOX_MULTI_ARCH generic to MFB_MERGER.
- comp: Added base class for PCIe Requesters in cocotbext.
- comp: Introduced PCIe-specific driver for AXI4-stream bus in cocotbext.
- comp: Implemented out-of-order completion scheduling in PCIe Requesters.
- comp: Implemented splitting of RC messages according to MPS in cocotbext-pcie.
- comp: Added fake zero-length shift register variant to base-shreg.
- comp: Introduced experimental support for vhdl_ls language server.
- comp: Added all_modules Makefile target for generating vhdl_ls.toml.
- comp: Added ASFIFO support for TUSER signal.
- dma: Added asynchronous sending of MVB and MFB transactions in DMA Calypte.
- dma: Added convert2string to DMA model output transaction.
- dma: Added constraints for channel control sequence randomization in DMA Calypte UVM.
- uvm: Added validation for adequate data size in PCIE-AXI.
- uvm: Added AXI RQ support on MFB interface in PCIE_MFB.
- uvm: Added macros to simplify dist constraint generation.
- uvm: Added pull-up reset at DMA Calypte verification start.
- uvm: Replaced LVA/LV agents with unified PCIe agent in DMA Calypte.
- uvm: Created UVM verification for ASFIFOX.
- uvm: Added Jenkins verification file for AXI tools.
- uvm: Created probe for MVB interface.
- uvm: Included NDK macros in network_mod verification.
- uvm: Implemented LVA to AXI converter.
- docs: Added cocotb tips and tricks on how to use probes.
- docs: Added e-INFRA CZ acknowledgment.
- docs: Added cocotb tips for debug logging, random seed and optional signals.
- docs: Described manual test build in cocotb documentation.
- docs: Updated known limitations with DPDK settings info.
- docs: Updated known limitations maximal jumbo frames section.
- docs: Added documentation build script.

### Changed
- build: Set Vivado 2025.1 as default.
- build: Switched to Calendar Versioning (YYYY.MM.MICRO).
- build: Removed automatic restart on Modelsim simulation start.
- comp: Used barrel_shifter_gen implementation in barrel-shifter for better performance.
- comp: Set FIFOX_MULTI_ARCH to FULL in dma_up_merger_i (PTC).
- comp: Removed DEVICE_WITH_DSP_CNT parameter from RX_MAC_LITE.
- comp: Optimized RX_MAC_LITE verification speed.
- comp: Reduced latency of RX_MAC_LITE check stage.
- comp: Reduced latency of RX_MAC_LITE SEG adapter.
- comp: Reduced mfb_frame_len_i latency in TX_MAC_LITE to save resources.
- docs: Refactored basic_cocotb_test guide for better readability.
- docs: Reordered cocotb documentation pages.
- docs: Updated MFB Merger documentation.

### Removed
- comp: Removed NDK version numbers from core_const.
- comp: Removed obsolete mfb_merger_old component.
- comp: Removed AXI_PIPE component (replaced by AXIS_PIPE from axis_tools).

### Fixed
- cards: Fixed HBM reset polarity on N5014 card.
- cards: Fixed PCIE_GEN propagation to CARD_ARCHGRP on Alveo-U55C.
- cards: Fixed RR_ARBITER ACK port width.
- ci: Updated vsg to version 3.35.0.
- ci: Disabled VSG rules use_clause_001, process_034, and process_035.
- cocotb: Fixed invalid signal list concatenation in Axi4StreamMaster.
- cocotb: Removed ugly constant in MFB monitor.
- cocotb: Fixed AvstCreditRequester to reflect changes in AvstPcieDriverMaster.
- cocotb: Fixed address and length computation using FBE/LBE in Axi4S and AvstRequester.
- cocotb: Added 'resource' property to fdt in create_dtb_simple.
- cocotb: Fixed default gRPC server port to 0.
- comp: Fixed F-TILE clock connections in network-mod.
- comp: Fixed MII error propagation in avst_adapter.
- comp: Fixed error register setting during SOF and packet reception in network_mod.
- comp: Fixed register width in axis_head_trimmer.
- comp: Fixed shreg_ok detection and cleanup signals in axis_head_trimmer.
- comp: Added START_ENABLE to control extraction per protocol in axis_eth_parser.
- comp: Fixed extracted_headers_to_slv in axis_eth_parser pkg.
- comp: Fixed signal validity check before FSM state transition in axis_packet_concatenator.
- comp: Fixed np_lutram usage with zero writing ports in dma-calypte.
- comp: Fixed locally-static issues in dma-calypte.
- comp: Fixed status check when shakedown architecture is not set in fifox_multi-uvm.
- comp: Fixed read vector generation logic in fifox_multi-uvm.
- comp: Disconnected software reset from status environment in fifox_multi-uvm.
- comp: Fixed empty signal name in message in fifox_uvm.
- comp: Changed fifox_multi architecture due to performance issues in mfb_discarder.
- comp: Fixed missing unique name for local count_ones function in mfb_generator.
- comp: Fixed byte-order mismatch and missing negation in L3/L4 in mfb_checksum_l3l4.
- comp: Fixed integer overflow in base computation in mi_splitter.
- comp: Fixed locally-static issues in mi_splitter and rand_generator.
- comp: Fixed Vivado bug in mux (reverted rotate implementation).
- comp: Fixed calculation of length, address, and first/last IB in pcie-pkt_reader.
- comp: Fixed calculation of length, address, and first/last IB in pcie-pkt_writer.
- comp: Fixed round up when converting length in bytes to dwords in pcie-pkt_writer.
- comp: Fixed errors discovered due to testing split PCIe completions in pcie-pkt_reader.
- comp: Fixed duplicate architecture name in hwid.
- comp: Fixed clocking ports in mul48_top.
- comp: Fixed default generic values in dma_calypte_debug, mem_tester, and and components.
- comp: Fixed incorrect DDR_S_AXI_RREADY setting in axi2avmm_ddr_bridge.
- comp: Fixed duplicate local entity names in flu_tools packet_insert_bytes.
- comp: Fixed app_conf.tcl to use OFM_PATH variable for VERSION file.
- comp: Fixed reset timing in axi2mfb and mfb2axi after environment enable.
- uvm: Fixed hotfix of Intel E-Tile network module in network_mod-uvm.
- uvm: Fixed MAC address configuration print in network_mod-uvm.
- uvm: Fixed uvm_component path in DMA Calypte speed verification.
- uvm: Fixed msg variable clearing before reuse in DMA Calypte UVM.
- uvm: Fixed syntax when printing error message in DMA Calypte UVM.
- uvm: Fixed high-level sequence create transaction inside clock cycle in uvm-axi.
- uvm: Fixed constant to parameter conversion.
- uvm: Fixed LOGIC_VECTOR_ARRAY sequencer DB registration macro.
- docs: Fixed web formatting in UVM env/pkg.sv documentation.
- docs: Removed contact for author from configuration docs.
- docs: Fixed various errors in Sphinx documentation.

## [0.13.0] - 2026-03-13

### Added
- cards: Added support for IA-860m card.
- cards: Added support for FB2CDG1 card with AGMF039R47A1E2VC.
- cards: Added support for Silicom N5014 card.
- cards: Introduced BMC_ENABLE core parameter for FB2CDG1 and IA-440i cards.
- core: Added support for setting F-TILE VSR mode via generic.
- comp: Introduced MFB_CHECKSUM_L3L4 module.
- comp: Introduced MFB Discarder component.
- comp: Added Chaskey hash function (firmware, software, SystemVerilog, Python).
- cocotb: Added ScapyPacketGenerator to ofm/utils.
- cocotb: Added support for optional signals in MFB driver and monitor.
- dma: Added support for Peer-to-Peer communication in DMA Calypte.
- dma: Added update of pointer through PCIe interface in DMA Calypte.
- dma: Added bifurcation support in DMA Calypte.
- uvm: Introduced NDK registration macros for UVM.
- uvm: Added new PCIe completer sequences (big/small, stop, minimal/maximal payload).
- ci: Introduced PCIe Packet Writer.
- ci: Added CI for mem_tester Python software.

### Changed
- core: Improved performance by enabling middle FIFOs in merger of ETH channels.
- core: Adjusted resize settings of MFB parameters in RX MAC for better throughput.
- dma: Increased throughput and improved channel start logic.
- build: Used PLATFORM_TAGS for correct source selection.
- build: Added workaround for vmake issue with PSL files in Questa.
- docs: Updated documentation build process and added TODOs.
- uvm: Unified sequence names and improved parameter formatting.
- ver: Removed old and problematic CROSSBARX verification.

### Removed
- uvm: Removed TX sequences from multiple verification components.

### Fixed
- cocotb: Fixed missing card_name variants in nfbdevice.
- cards: Fixed ETH IP for Vivado 25.1 on FB2CGHH card.
- core: Fixed F-Tile XCVR initialization and interconnect.
- core: Fixed handling of MFB MII error signal in E-Tile network module.
- comp: Fixed barrel shifter implementation (use barrel_shifter instead of barrel_shifter_gen).
- comp: Fixed MVB LUT RAM to allow SW_WIDTH > LUT_WIDTH.
- comp: Fixed axis_frame_fracturer locally static expression for nvc.
- build: Fixed Modules.tcl missing ENTITY_BASE for ver/dut component.
- uvm: Fixed PCIe reset dependency in PCIE_MOD verification.
- uvm: Fixed drop probe parameters after changes in RX MAC.
- dma: Fixed assignment to memory array when more than 32 channels are used.
- sw: Fixed GLS muxes default state when stopping MFB generator.

## [0.12.0] - 2025-10-02

### Added
- cocotb: Added basic nvm-sim support.
- cocotb: Added support for Silicom FB2CDG1 card in top-level-sim.
- cards: Added support for IA-440i card with AGIB023R18A1E1VC.
- cards: Added external PPS support on N6010, IA-440i, agi-fh400g cards.
- cards: Introduced support for boot controller for Alveo-U200 card.
- core: Introduced support for external PPS signal.
- comp: Introduced spookyhash component.
- comp: Introduced MFB_SWITCH_SIMPLE component.
- comp: Added IPv4/UDP support to MFB Generator.
- docs: Introduced Known Limitations section in NDK documentation.
- dma: Introduced support for wide pointers over 16 bits in DMA Calypte.
- ci: Introduced vhdl-style-guide tool to check VHDL in CI stage.

### Changed
- cocotb: Huge improved cocotb enviroment.
- build: Updated default Agilex device in build system.
- cards: Enabled experimental configuration PCIE_CONF=1xGen5x16 for AGI-FH400G card.
- core: Used UNITID to route to individual DMA endpoints instead of tags.
- core: Improved link status decoding in MII adapter.
- core: Improved sequence decoder, add sequence, remote fault, etc.
- core: Adjusted HDM_MFB_FIFO_DEPTH for up to 64 MPS PCIe transactions.
- comp: Added optional input MFB FIFO to MFB_SPLITTER and MFB_MERGER components.
- docs: Improved documentation of NDK-FPGA.
- uvm: Improved PCIE_MOD and NET_MOD verifications.
- uvm: Improved DMA Calypte verification.
- uvm: Improved UVM verification framework.
- uvm: Improved MTU packet support in UVM.
- sw: Updated recommended tool versions, see README.md file.
- ci: Improved Jenkins files for verifications.

### Removed
- cocotb: Removed old cocotb examples.
- comp: Removed old simulation of asfifo_bram.

### Fixed
- cocotb: Fixed support multiple completions for one request (large MI reads).
- cards: Fixed case-sensitive F-Tile constraints.
- cards: Fixed pull-ups to QSFP_MODPRS_N and QSFP_INT_N on N6010 card.
- cards: Fixed name of PCIE clock for x8 PCIe endpoint on Alveo-U55C.
- cards: Added temporary underclocking of R-Tile PCIe Gen5x16 IP on IA440i card.
- cards: Replaced XCI files with TCL scripts on Alveo-U55C.
- core: Fixed dma_ports_per_ep in dts_pcie_ctrl_dbg.
- core: Fixed missing PCIE_ENDPOINTS in dts_ndp_core_main_mi.
- core: Used full MAC for 40GbE on Ultrascale+ FPGAs.
- core: Fixed MAC link status for 10/25G Intel E-tile FPGAs.
- core: Fixed HDM_MFB_FIFO_DEPTH calculation, MPS is in dwords
- core: Removed unused PFC ports for compatibility with Quartus 25.1
- core: Removed GLS nodes in DeviceTree when disabled.
- core: Fixed Straddling mechanism for AMD PCIe AXI/MFB converters.
- core: Fixed link error timeout counter logic in MII adapter.
- core: Fixed local fault sequence decoding on 10GE links.
- comp: Removed disable_chainout port from tennm_mac in DSP atom, necessary for Quartus 25.1.
- comp: Fixed MVB pipe settings in METADATA_EXTRACTOR.
- comp: Fixed case-sensitive constraints in ASYNC_OPEN_LOOP.
- comp: Reduced MFB splitter array range.
- dma: Fixed reset internal EOF_POS value in DMA Calypte.
- dma: Fixed derivation of channel index from metadata in DMA Calypte.
- uvm: Fixed generating vld when src_rdy is zero in MVB driver.
- uvm: Fixed byte ordering in LBUS/CMAC UVM monitor.
- sw: Fixed path for GLS using "nfb-bus -l" in GLS script.

## [0.11.0] - 2025-07-10

### Added
- cocotb: Added R/F-Tile support to top-level-sim.
- cards: Added custom QSFP I2C controller to Devicetree on IA-440I.
- cards: Added second BMC node for QSFP I2C access on IA-440I.
- cards: Introduced preliminary support for Silicom fb2CDg1@AGM39D-2 (ThunderFjord) card.
- core: Added support for custom QSFP_I2C controllers.
- core: Added option to remap QSFP lanes to Ethernet channels in Network module.
- comp: Added new stats counters to RX/TX_MAC_LITE component.
- comp: Introduced AXIS_SWITCH, AXIS_MERGER, AXIS_SPLITTER components.
- comp: Added tuser signal to AXI2MFB, AXI_PIPE components.
- comp: Added option to disable shared regions in MFB_MVB_PREPENDER, MFB_FRAME_EXTENDER, MFB_USER_PACKET_GEN.
- comp: Added the ofm-gls commandline Python tool for Gen Loop Switch (GLS) component.
- docs: Introduced documentation of top-level-sim and verification enviroment based on cocotb.
- uvm: Added option to generate broadcast MAC addresses to the flowtest sequence.

### Changed
- cocotb: Improved AXI-Stream monitor/driver.
- cards: Overclocked PCIe module to 500MHz for IA-440i card.
- core: Improved DeviceTree generation.
- core: Improved timing in PTC, MTC and Network module.
- comp: Changed dynamic VHDL assertion to PSL assertions.
- comp: Updated the Python module for MFB Generator and Gen Loop Switch (GLS) component.
- comp: Improved MFB MVB Prepender, Shakedown, Packet Planner, MVB Fork components.
- comp: Added and used more error inputs to RX_MAC_LITE.
- comp: Allowed statistics counting when RX_MAC_LITE is disabled.
- comp: Allowed frame dropping when TX_MAC_LITE is disabled.
- docs: Improved NDK-FPGA documentation.
- uvm: Changed data type of the conf_ipv6 and conf_ipv4 in APP-UVM.
- uvm: Improved PCIE_MOD and NET_MOD verifications.
- uvm: Improved packet generators.
- ver: Improved old verification framework.

### Removed
- comp: Removed unused constraints in CrossbarX module.
- uvm: Removed byte_array_* environment and agent.
- ver: Removed MTC, PTC old verifications.

### Fixed
- cards: Set PCIe and DMA pblocks on Alveo U55C.
- cards: Split general constraints into sets of common and specific constraints on AGI-FH400G.
- cards: Fixed power management settings for AGI-FH400G board revision 2.
- cards: Fixed fb2cghh BMC driver.
- core: Fixed CLK delta delay problem in NetMod.
- core: Fixed number of Eth streams for Mode 1 in DeviceTree.
- core: Adjusted width of signals/ports for TS Demo.
- app: Fixed TSU connection in Minimal APP UVM testbench.
- dma: Fixed generation of unaligned transactions by MTU.
- uvm: Fixed the division error in stats count when numbers of values is zero.
- uvm: Changed register macro to register macro with parameter in uvm_logic_vector_array.
- uvm: Changed parent class sequence sequence_lib_pcie_rx.
- uvm: Fixed assign start time to uvm_logic_vector_array::sequence_item from avst::sequence_item.
- uvm: Added address when address number is less that two in sequence_flowtest.
- ver: Fixed error report of PCIe trans over PAGE.
- ver: Check MPS with dword instead bytes.

## [0.10.2] - 2025-03-26

### Fixed
- comp: Added missing resize for gen_offset signal assignment in MFB_FRAME_EXTENDER.
- comp: Fixed misstyped variable in the GLS Python module.

## [0.10.1] - 2025-03-26

### Fixed
- comp: Fixed width of some rx_mvb_* signals in MFB_FRAME_EXTENDER.
- comp: Fixed width of s_rx_new_len signal in MFB_FRAME_TRIMMER.
- app: Fixed DDR reset timing issues in MEM_TESTER_WRAP module.
- uvm: Fixed CLK_ETH in E-Tile and CMAC verification testbenches.

## [0.10.0] - 2025-03-25

### Added
- cards: Introduced support for Napatech NT200A02 card.
- cards: Introduced boot controller for the Bittware IA-440i card.
- cards: Introduced DDR4 memory support for the Bittware IA-440i card.
- build: Introduced loading device tree files to verifications.
- core: Introduced parameterizable IOPLL for Altera FPGAs.
- core: Added propagation the PCIE_GEN parameter to the PCIE_CORE module.
- core: Integrated the frequency meter to the fpga_common.
- comp: Introduced MFB MVB Prepender component.
- comp: Introduced the frequency_meter component include Python module.
- comp: Introduced the Python module for MFB Generator component.
- comp: Introduced the Python module for Gen Loop Switch (GLS) component.
- comp: Added function for ORing together all items of an array into one vector in type_pack.
- comp: Added function to resize items of an array in type_pack.
- docs: Introduced NDK performance report.
- uvm: Added interface properties to check correct behavioral in pcie-adapter-ver.
- uvm: Added verification for MVB_MERGE_STREAMS, MFB_FRAME_TRIMMER, MFB_FRAME_EXTENDER, MVB_SHAKEDOWN components.
- uvm: Added sequence_min_max to uvm_logic_vector sequence library.
- uvm: Added the sequence_inverted_gauss sequence.
- uvm: Added support for build device tree in verifications.
- ver: Created mvb speed meter for old verification.

### Changed
- cocotb: Update cocotb verifications for MVB_HASH_TABLE_SIMPLE and MVB_FIFOX.
- build: Added print running time to end of simulation in multiver script.
- cards: Set PCIe Gen5 x8x8 mode as default for IA-440i card.
- cards: Made AGI-FH400G-REV0 card work again with older Quartus.
- core: Added SDM_CTRL architecture compatible with older Quartus.
- core: Revised R-Tile PCIe IP and add Gen4 x16 mode.
- dma: Registered DMA Calypte reset for better timing.
- dma: Refactored DMA Calypte include docs.
- app: Set DMA channels to 32 on IA-440i card in Minimal app.
- app: Used PCIE_CONF in FW build name.
- app: Used 16 channels for DMA Calypte on R-Tile FPGAs.
- uvm: Improved comparing data in scoreboard.

### Removed
- cards: Removed DK-DEV-AGI027RES card support.

### Fixed
- build: Fixed post-place physical optimization directive setting in Vivado.
- cards: Fixed DMA_ENDPOINTS calculation on R-Tile cards.
- core: Fixed multi-region support in DMA Calypte wrapper.
- comp: Fixed setting the 100GBASE-SR4 mode in the Ethernet MGMT.
- comp: Fixed optional PMA_TX_FAULT input in the Ethernet MGMT.
- comp: Fixed fix latency histogram in MEM_TESTER component.
- comp: Fixed test results checks in MEM_TESTER component.
- comp: Removed ambiguous behaviour in MVB_DEMUX component due to DST/DST RDY loop.
- comp: Fixed open ndp_read in dma tests and fix typo in dma_tx test in GLS script.
- comp: Used MTU_PKT instead of LEN_WIDTH in entity and prevent bit overflow in MFB_FRAME_TRIMMER. (BREAKING CHANGE!)
- comp: Increased the length of signals to prevent a bit overflow in MFB_FRAME_EXTENDER. (BREAKING CHANGE!)
- dma: Fixed send stop request after pointers have same values in DMA_CALYPTE.
- uvm: Removed copy sw pointer from HW pointer when driver is shutting down channel in DMA_CALYPTE.
- uvm: Fixed start generating data after first ready is set, reset ocurres.
- uvm: Fixed generating valid signal with specific ready latency on AVST.

## [0.9.0] - 2025-01-13

### Added
- cocotb: Introduced gRPC servicer and server including an example for external process interaction.
- build: Introduced support for IP generation using TCL on Stratix 10 FPGAs.
- cards: Added PCI BAR2 to UltraScale+ cards and Intel FPGA cards with P-Tile (required for DMA Calypte).
- cards: Introduced support for Bittware IA-440i card.
- cards: Introduced support for iWave G35P card.
- core: Introduced implementation of 4x10G and 4x25G network_mod_core for UltraScale+ FPGAs (requires closed-source submodules).
- core: Added option (on by default) to drop frames in TX_MAC_LITE when the link is down.
- comp: Introduced new components: AXIS_ASFIFOX.

### Changed
- cocotb: Reworked Cocotb MI driver.
- build: Unified tcl scripts for IP generation on UltraScale+ cards and Intel FPGA cards with P-Tile.
- build: DMA_DEBUG_ENABLE parameter is passed upon the `make` command.
- build: Made the DMA_MODULES parameter part of the generated VHDL package.
- comp: Replaced /dev/nfb0 by real default device (selected by libnfb) in all pynfb tools.
- comp: Reworked TSU_ASYNC component supporting a timeout.
- card: Enabled support for DMA Calypte on the DK-DEV-1SDX-P card.
- card: Changed the default PCIe configuration on DK-DEV-1SDX-P card to 1xGen4x16.
- docs: Improved the documentation of MFB_FRAME_EXTENDER, MFB_USER_PACKET_GEN.
- dma: Disabled unused speed meters in DMA Medusa (saving FPGA resources).
- dma: Added several optimizations in DMA Calypte (especially timing optimization).
- uvm: Improved sequence_main in APP CORE verification.
- uvm: Improved Network Module verification.
- uvm: Improved DMA Calypte verification.
- ver: Improved DMA Medusa verification (especially removed PTC and PCIe adapters).

### Removed
- core: Removed obsolete PCI generics from FPGA_COMMON.
- core: Removed obsolete parameter DMA_400G_DEMO.
- comp: Removed old unused components (MI_REGISTER_ARRAY, MULTI_FIFO, FIFO_N1, INSPECTOR, TS_SYNC).
- uvm: Removed obsolete revision of UVM packet generator.

### Fixed
- card: Fixed assign constant when DDR_PORTS <=1 on fb2cghh card.
- comp: Fixed assignment of FBE and LBE in PCIE_CQ_AXI2MFB module.
- dma: Deactivated relaxed ordering (considered unsafe) in RX DMA Calypte.
- dma: Allowed only one in-progress update per channel in RX DMA Medusa.
- dma: Allowed a channel to be turned off only when an update in RX DMA Medusa is not in progress.
- dma: Propagated the DBG_CNTR_EN parameter to the DMA_CTRL module in RX DMA Medusa (option to save FPGA resources).
- dma: Fixed size of FIFO for PCIe response address in TX DMA Medusa.
- dma: Fixed the calculation of buffers size in DMA Medusa.
- dma: Fixed early PCIe header drop in RX DMA Calypte.
- dma: Fixed enable of LBE register when generating BE vector in TX DMA Calypte.
- dma: Fixed FIFOX_MULTI memory type in TX DMA Calypte for better compatibilty with Altera FPGAs.
- app: Fixed important missing generics for the MEM_LOGGER instance in Minimal app.
- uvm: Fixed deprecated KeysView import in FlowTest Python generator.
- uvm: Fixed correction of protocol weights after the last MPLS in the UVM packet generator.

## [0.8.0] - 2024-11-19

### Added
- cocotb: Introduced generator of random integers.
- cocotb: Introduced MVB rate limiter.
- build: Introduced EXPERIMENTAL env.sh file with mandatory environment variables.
- build: Introduced PLATFORM_TAGS variable for platform, replacement for SYNTH_FLAGS(TOOL).
- build: Introduced templates for DTS generation.
- cards: Introduced support for Terasic A2700 Accelerator card.
- comp: Introduced new components: MFB_MVB_APPENDER, MVB_ITEM_COLLISION_RESOLVER, MVB_GATE, MEM_CLEAR.
- comp: Added packages for statistics processing in Data Logger component.
- core: Added MISC signals between Top-Level and APP/PCIE/NET core.
- core: Added optional low latency mode in Network Module for HFT applications.
- dma: Added performance counters to measure blocking behavior in RX DMA Calypte.
- uvm: Added support of the CMAC variant in Network Module verification.
- ver: Added meters to AVST(PCIE) and AXI(PCIE) for the old verification.
- pkg: Added two functions for slv array concatenation to TYPE_PACK.
- ci: Introduced checking of commit messages in MR using commitlint.

### Changed
- cocotb: Refactored implementation of MVB transactions and their usage in drivers and monitors.
- cocotb: Used prepare.sh + pyproject.toml instead of dep. list in cocotb top-level simulation.
- comp: Improved statistics processing for Data Logger component.
- comp: Refactored implementation of Histogramer component.
- comp: Refactored implementation of TCAM2 component.
- comp: Refactored implementation of MVB_TCAM component.
- core: Enabled Device Tree on all PCIe endpoints. This is required for proper identification of PCIe endpoints when bifurcation is enabled.
- core: Improved PCIe core and DMA Medusa optional debug telemetry.
- docs: Improved NDK-FPGA documentation.
- uvm: Improved print of MVB transaction for APP-UVM verifications.

### Removed
- comp: Remove old unused components (CLK_GEN, SQUARER, CAM, LED_CTRL, DMA_ASFIFO*, PAC_STATS*,
RATE_LIM*, FIFO_PIPE, HYPER_PIPE, WATCHDOG*).

### Fixed
- cocotb: Fixed SOF/EOF error checking in cocotb MFB monitor.
- comp: Fixed histogram box update in Histogramer component.
- core: Fixed width of demo/testing ports in Network Module.
- dma: Fixed MFB transaction size in DMA Medusa Updater module.
- uvm: Fixed LOGIC_VECTOR_ARRAY sequencer, the DB registration macro is now parameterized.
- uvm: Fixed count speed in MFB bus.
- ver: Fixed lot of small bugs in PCIe transactions in old verifications.

## [0.7.2] - 2024-10-17

### Fixed

- Fixed missing prefix DMA Medusa jenkins verification script.
- NFB-200G2QL: Fixed missing lock DNA_PORT2E to X0Y1 due to different Chip ID in each SLRs (private submodule).
- NFB-200G2QL: Fixed all PCIE paths for pblock (private submodule).

## [0.7.1] - 2024-10-16

### Fixed

- Fixed PCIE0 path for pblock to SLR1 on Netcope NFB-200G2QL card (private submodule).
- Fixed single-bit input problem on Agilex DSP counters in new Quartus.
- Fixed coding style in lots of files.
- Fixed Modules.tcl paths due to compatibility with new NDK-FPGA in external APPs.
- Fixed verification jenkins files.
- Fixed build jenkins files of APP-Minimal.

## [0.7.0] - 2024-10-09

- Initial release of NDK-FPGA. The changelog for the previous versions of this
  repository (formerly known as ndk-app-minimal) was not maintained,
  so the changelog starts here.
