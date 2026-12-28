module
public import RunGameZ.Normal65SmallNW.TableLLLL
public import RunGameZ.Normal65SmallNW.TableLLLR
public import RunGameZ.Normal65SmallNW.TableLLRL
public import RunGameZ.Normal65SmallNW.TableLLRR
public import RunGameZ.Normal65SmallNW.TableLRLL
public import RunGameZ.Normal65SmallNW.TableLRLR
public import RunGameZ.Normal65SmallNW.TableLRRL
public import RunGameZ.Normal65SmallNW.TableLRRR
public import RunGameZ.Normal65SmallNW.TableRLLL
public import RunGameZ.Normal65SmallNW.TableRLLR
public import RunGameZ.Normal65SmallNW.TableRLRL
public import RunGameZ.Normal65SmallNW.TableRLRR
public import RunGameZ.Normal65SmallNW.TableRRLL
public import RunGameZ.Normal65SmallNW.TableRRLR
public import RunGameZ.Normal65SmallNW.TableRRRL
public import RunGameZ.Normal65SmallNW.TableRRRR

@[expose] public section
namespace RunGameZ.Normal65Small
def n65NWS_7_8 : BinTree Fin3State :=
 .node (false, [((2,2),2),((3,2),1),((4,1),7),((4,0),1)]) n65NWS_15_16 n65NWS_23_16

def n65NWS_11_8 : BinTree Fin3State :=
 .node (false, [((2,2),3),((4,1),7),((4,0),1)]) n65NWS_19_16 n65NWS_27_16

def n65NWS_3_4 : BinTree Fin3State :=
 .node (false, [((3,2),1),((4,1),7),((4,0),1)]) n65NWS_7_8 n65NWS_11_8

def n65NWS_9_8 : BinTree Fin3State :=
 .node (false, [((2,3),1),((3,2),1),((4,1),7)]) n65NWS_17_16 n65NWS_25_16

def n65NWS_13_8 : BinTree Fin3State :=
 .node (false, [((4,2),2),((4,1),7)]) n65NWS_21_16 n65NWS_29_16

def n65NWS_5_4 : BinTree Fin3State :=
 .node (false, [((4,3),3)]) n65NWS_9_8 n65NWS_13_8

def n65NWS_1_2 : BinTree Fin3State :=
 .node (false, [((1,1),2),((2,0),14)]) n65NWS_3_4 n65NWS_5_4

def n65NWS_8_8 : BinTree Fin3State :=
 .node (false, [((3,3),1),((4,1),7),((4,0),1)]) n65NWS_16_16 n65NWS_24_16

def n65NWS_12_8 : BinTree Fin3State :=
 .node (false, [((2,2),4),((3,1),8)]) n65NWS_20_16 n65NWS_28_16

def n65NWS_4_4 : BinTree Fin3State :=
 .node (false, [((4,1),7)]) n65NWS_8_8 n65NWS_12_8

def n65NWS_10_8 : BinTree Fin3State :=
 .node (false, [((3,2),1),((4,2),5)]) n65NWS_18_16 n65NWS_26_16

def n65NWS_14_8 : BinTree Fin3State :=
 .node (false, [((2,3),1),((3,3),1),((4,1),7)]) n65NWS_22_16 n65NWS_30_16

def n65NWS_6_4 : BinTree Fin3State :=
 .node (false, [((2,2),1),((4,1),7),((4,0),1)]) n65NWS_10_8 n65NWS_14_8

def n65NWS_2_2 : BinTree Fin3State :=
 .node (false, [((2,1),13),((3,0),1)]) n65NWS_4_4 n65NWS_6_4

def n65NWS_0_1 : BinTree Fin3State :=
 .node (false, [((0,0),18)]) n65NWS_1_2 n65NWS_2_2


end RunGameZ.Normal65Small
