module
public import RunGameZ.Normal65SmallP.TableLLLL
public import RunGameZ.Normal65SmallP.TableLLLR
public import RunGameZ.Normal65SmallP.TableLLRL
public import RunGameZ.Normal65SmallP.TableLLRR
public import RunGameZ.Normal65SmallP.TableLRLL
public import RunGameZ.Normal65SmallP.TableLRLR
public import RunGameZ.Normal65SmallP.TableLRRL
public import RunGameZ.Normal65SmallP.TableLRRR
public import RunGameZ.Normal65SmallP.TableRLLL
public import RunGameZ.Normal65SmallP.TableRLLR
public import RunGameZ.Normal65SmallP.TableRLRL
public import RunGameZ.Normal65SmallP.TableRLRR
public import RunGameZ.Normal65SmallP.TableRRLL
public import RunGameZ.Normal65SmallP.TableRRLR
public import RunGameZ.Normal65SmallP.TableRRRL
public import RunGameZ.Normal65SmallP.TableRRRR

@[expose] public section
namespace RunGameZ.Normal65Small
def n65PS_7_8 : BinTree Fin3State :=
 .node (false, [((2,2),2),((3,2),1),((4,1),7),((4,0),1)]) n65PS_15_16 n65PS_23_16

def n65PS_11_8 : BinTree Fin3State :=
 .node (false, [((2,2),3),((4,1),7),((4,0),1)]) n65PS_19_16 n65PS_27_16

def n65PS_3_4 : BinTree Fin3State :=
 .node (false, [((3,2),1),((4,1),7),((4,0),1)]) n65PS_7_8 n65PS_11_8

def n65PS_9_8 : BinTree Fin3State :=
 .node (false, [((2,3),1),((3,2),1),((4,1),7)]) n65PS_17_16 n65PS_25_16

def n65PS_13_8 : BinTree Fin3State :=
 .node (false, [((4,2),2),((4,1),7)]) n65PS_21_16 n65PS_29_16

def n65PS_5_4 : BinTree Fin3State :=
 .node (false, [((4,3),3)]) n65PS_9_8 n65PS_13_8

def n65PS_1_2 : BinTree Fin3State :=
 .node (false, [((1,2),2),((2,0),14)]) n65PS_3_4 n65PS_5_4

def n65PS_8_8 : BinTree Fin3State :=
 .node (false, [((3,3),1),((4,1),7),((4,0),1)]) n65PS_16_16 n65PS_24_16

def n65PS_12_8 : BinTree Fin3State :=
 .node (false, [((2,2),4),((3,1),8)]) n65PS_20_16 n65PS_28_16

def n65PS_4_4 : BinTree Fin3State :=
 .node (false, [((4,1),7)]) n65PS_8_8 n65PS_12_8

def n65PS_10_8 : BinTree Fin3State :=
 .node (false, [((3,2),1),((4,2),5)]) n65PS_18_16 n65PS_26_16

def n65PS_14_8 : BinTree Fin3State :=
 .node (false, [((2,3),1),((3,3),1),((4,1),7)]) n65PS_22_16 n65PS_30_16

def n65PS_6_4 : BinTree Fin3State :=
 .node (false, [((2,2),1),((4,1),7),((4,0),1)]) n65PS_10_8 n65PS_14_8

def n65PS_2_2 : BinTree Fin3State :=
 .node (false, [((2,2),1),((2,1),12),((3,0),1)]) n65PS_4_4 n65PS_6_4

def n65PS_0_1 : BinTree Fin3State :=
 .node (false, [((0,1),4),((1,0),14)]) n65PS_1_2 n65PS_2_2


end RunGameZ.Normal65Small
