module
public import RunGameZ.SharpOnset.TableLLLL
public import RunGameZ.SharpOnset.TableLLLR
public import RunGameZ.SharpOnset.TableLLRL
public import RunGameZ.SharpOnset.TableLLRR
public import RunGameZ.SharpOnset.TableLRLL
public import RunGameZ.SharpOnset.TableLRLR
public import RunGameZ.SharpOnset.TableLRRL
public import RunGameZ.SharpOnset.TableLRRR
public import RunGameZ.SharpOnset.TableRLLL
public import RunGameZ.SharpOnset.TableRLLR
public import RunGameZ.SharpOnset.TableRLRL
public import RunGameZ.SharpOnset.TableRLRR
public import RunGameZ.SharpOnset.TableRRLL
public import RunGameZ.SharpOnset.TableRRLR
public import RunGameZ.SharpOnset.TableRRRL
public import RunGameZ.SharpOnset.TableRRRR

@[expose] public section
namespace RunGameZ.SharpOnset
def pLLL : BinTree SFPos :=
  .node [] pLLLL pLLLR
def pLLR : BinTree SFPos :=
  .node [((2,3),2),((4,1),2)] pLLRL pLLRR
def pLL : BinTree SFPos :=
  .node [((1,2),5),((2,2),3),((3,1),3),((3,0),3)] pLLL pLLR
def pLRL : BinTree SFPos :=
  .node [((3,3),1),((4,2),1)] pLRLL pLRLR
def pLRR : BinTree SFPos :=
  .node [((2,3),1),((3,3),1),((4,2),1),((4,1),2)] pLRRL pLRRR
def pLR : BinTree SFPos :=
  .node [((2,3),1),((2,2),5),((3,1),4)] pLRL pLRR
def pL : BinTree SFPos :=
  .node [((0,2),1),((1,1),11),((2,0),6)] pLL pLR
def pRLL : BinTree SFPos :=
  .node [((2,3),2),((4,2),1),((4,1),2)] pRLLL pRLLR
def pRLR : BinTree SFPos :=
  .node [((4,1),2)] pRLRL pRLRR
def pRL : BinTree SFPos :=
  .node [((1,3),2),((2,2),5),((3,1),4),((4,0),1)] pRLL pRLR
def pRRL : BinTree SFPos :=
  .node [((2,3),2),((3,3),1),((4,2),1),((4,1),2)] pRRLL pRRLR
def pRRR : BinTree SFPos :=
  .node [((2,3),2),((4,2),1),((4,1),1)] pRRRL pRRRR
def pRR : BinTree SFPos :=
  .node [((4,2),1),((4,1),2)] pRRL pRRR
def pR : BinTree SFPos :=
  .node [((1,1),11),((2,1),2),((3,0),3)] pRL pRR
def pRoot : BinTree SFPos :=
  .node [((0,1),4),((1,0),16)] pL pR

end RunGameZ.SharpOnset
