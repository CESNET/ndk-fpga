// scoreboard.sv
// Copyright (C) 2020 CESNET z. s. p. o.
// Author(s): Jakub Cabal <cabal@cesnet.cz>
//
// SPDX-License-Identifier: BSD-3-Clause

import sv_common_pkg::*;
import sv_mfb_pkg::*;

// Model of the flow_mix function in MFB_GENERATOR
function automatic bit [31:0] flow_mix(bit [31:0] x);
    bit [31:0] v;
    v = x ^ (x << 12);
    v = v ^ (v >> 4);
    v = (~v) + (v << 7);
    v = v ^ (v >> 6);
    v = v ^ (v << 8);
    v = v + (v << 5);
    v = v ^ (v >> 16);
    return v;
endfunction

class ScoreboardMonitorCbs extends MonitorCbs;
    longint cnt;
    int expPktLen;
    // Value of the flow control register (0x2C) and of the SRC IP mask (0x28)
    bit [31:0] flowCtrl;
    bit [31:0] srcIpMask;
    // Expected MAC addresses, first byte on the wire in bits 47:40
    bit [47:0] dstMac;
    bit [47:0] srcMac;

    function new ();
        cnt = 0;
        expPktLen = 0;
        flowCtrl = 0;
        srcIpMask = '1;
        dstMac = 48'hFFFFFFFFFFFF;
        srcMac = 48'h001117600000;
    endfunction

    virtual task post_rx(Transaction transaction, string inst);
        MfbTransaction #(MFB_ITEM_WIDTH) mfbTrans;
        int pktLen;
        int error;
        bit [31:0] idx;
        bit [31:0] expSrcIp;
        bit [31:0] srcIp;
        error = 0;
        $cast(mfbTrans, transaction);

        // With per_pkt = 1 the SRC IP address is derived from the packet index.
        // The test starts the index from 0 before each run, the same as cnt.
        if (flowCtrl[0]) begin
            idx = cnt >> flowCtrl[7:4];
            expSrcIp = (flowCtrl[1] ? flow_mix(idx) : idx) & srcIpMask;
            // The register holds the address as a number, its most significant byte is the first on the wire.
            srcIp = {mfbTrans.data[26], mfbTrans.data[27], mfbTrans.data[28], mfbTrans.data[29]};
            if (srcIp != expSrcIp) begin
                $write("SRC IP address of packet %0d is 0x%08h, expected 0x%08h\n", cnt, srcIp, expSrcIp);
                error = 1;
            end
        end
        cnt = cnt + 1;
        //transaction.display();

        if (mfbTrans.data.size() != expPktLen)
            error = 1;
        // verify DST and SRC MAC address, the first byte of each is its most significant one
        for(int j=0; j < 6; j++) begin
            if(dstMac[47-j*8 -: 8] != mfbTrans.data[j]) begin
                $write("Byte %1d does not match\n", j);
                error = 1;
            end
            if(srcMac[47-j*8 -: 8] != mfbTrans.data[6+j]) begin
                $write("Byte %1d does not match\n", 6+j);
                error = 1;
            end
        end

        if (error == 1) begin
            $write("Transaction with bad length or bytes! Expected length is %0d.\n", expPktLen);
            $timeformat(-9, 3, " ns", 8);
            $write("Time: %t\n", $time);
            transaction.display();
            $stop;
        end;
    endtask
endclass

class Scoreboard;
    ScoreboardMonitorCbs monitorCbs;

    function new ();
        monitorCbs = new();
    endfunction

    task display();
        $write("%0d transactions received by monitor.\n", this.monitorCbs.cnt);
    endtask

    task setPktLen(int length);
        this.monitorCbs.expPktLen = length;
        this.monitorCbs.cnt = 0;
    endtask

    task setFlow(bit [31:0] flow_ctrl, bit [31:0] src_ip_mask);
        this.monitorCbs.flowCtrl = flow_ctrl;
        this.monitorCbs.srcIpMask = src_ip_mask;
    endtask

    task setMacs(bit [47:0] dst_mac, bit [47:0] src_mac);
        this.monitorCbs.dstMac = dst_mac;
        this.monitorCbs.srcMac = src_mac;
    endtask

    function longint getPktCounter();
        return this.monitorCbs.cnt;
    endfunction;

endclass
