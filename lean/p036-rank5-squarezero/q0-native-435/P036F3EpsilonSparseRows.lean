import P036F3EpsilonSparseSound
/- UNCOMPILED exact descriptor table. All coefficient lists are the
   frozen pointwise operator/source equations, no new solver. -/
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

def opTerms : Nat→OpPoly
  | 0=>[([false,false,false],1),([false,false,false,false],2)]
  | 1=>[([false,false,true],2),([false,false,false],1),([false,false,false,false],2),([false,false,false,true],2),([false,false,true,false],2),([false,false,true,true],2),([false,true,true],2),([false,true,false],1),([false,true,false,false],2),([false,true,false,true],2),([false,true,true,false],2),([false,true,true,true],2),([true,false,true],2),([true,false,false],1),([true,false,false,false],2),([true,false,false,true],2),([true,false,true,false],2),([true,false,true,true],2),([true,true,true],2),([true,true,false],1),([true,true,false,false],2),([true,true,false,true],2),([true,true,true,false],2),([true,true,true,true],2)]
  | 2=>[([false,false,true],1),([false,false,false],1),([false,false,false,false],2),([false,false,false,true],1),([false,false,true,false],1),([false,false,true,true],2),([false,true,true],2),([false,true,false],2),([false,true,false,false],1),([false,true,false,true],2),([false,true,true,false],2),([false,true,true,true],1),([true,false,true],2),([true,false,false],2),([true,false,false,false],1),([true,false,false,true],2),([true,false,true,false],2),([true,false,true,true],1),([true,true,true],1),([true,true,false],1),([true,true,false,false],2),([true,true,false,true],1),([true,true,true,false],1),([true,true,true,true],2)]
  | _=>[]

def sourceTerms : Nat→Expr
  | 1=>[(([false,false],false),1),(([false,false,false],false),2),(([false,false,true],false),2),(([false,true],false),1),(([false,true,false],false),2),(([false,true,true],false),2),(([true,false],false),1),(([true,false,false],false),2),(([true,false,true],false),2),(([true,true],false),1),(([true,true,false],false),2),(([true,true,true],false),2),(([false,false],true),1),(([false,false,false],true),1),(([false,false,true],true),1),(([false,true],true),1),(([false,true,false],true),1),(([false,true,true],true),1),(([true,false],true),1),(([true,false,false],true),1),(([true,false,true],true),1),(([true,true],true),1),(([true,true,false],true),1),(([true,true,true],true),1)]
  | 2=>[(([false,false],false),1),(([false,false,false],false),2),(([false,false,true],false),1),(([false,true],false),2),(([false,true,false],false),1),(([false,true,true],false),2),(([true,false],false),2),(([true,false,false],false),1),(([true,false,true],false),2),(([true,true],false),1),(([true,true,false],false),2),(([true,true,true],false),1),(([false,false],true),2),(([false,false,false],true),2),(([false,false,true],true),1),(([false,true],true),1),(([false,true,false],true),1),(([false,true,true],true),2),(([true,false],true),1),(([true,false,false],true),1),(([true,false,true],true),2),(([true,true],true),2),(([true,true,false],true),2),(([true,true,true],true),1)]
  | _=>[]

def row : Desc→Expr
  | .op t u s tag=>rowOp u s tag (opTerms t)
  | .source t u=>rowPre u (sourceTerms t)
  | .A4 u s tag=>rowOp u s tag [([true,true,true,true],1)]
  | .A3w u=>rowPre u [(([true,true,true],true),1)]
  | .none=>[]

theorem op_eval_zero {A J:Ew}{v w:W}(h:WordRel J A v w) (t:Nat) (x:W):
    evalOp A J x (opTerms t)=0:=by
  rcases t with _|t
  · simpa [opTerms,evalOp,word,letter,Module.End.mul_apply,Module.End.one_apply,
      show (2:F)=-1 by decide,neg_one_smul] using h.op0 x
  rcases t with _|t
  · simpa [opTerms,evalOp,word,letter,Module.End.mul_apply,Module.End.one_apply,
      show (2:F)=-1 by decide,neg_one_smul,add_assoc] using h.op1 x
  rcases t with _|t
  · simpa [opTerms,evalOp,word,letter,Module.End.mul_apply,Module.End.one_apply,
      show (2:F)=-1 by decide,neg_one_smul,add_assoc] using h.op2 x
  · rfl

theorem source_eval_zero {A J:Ew}{v w:W}(h:WordRel J A v w) (t:Nat):
    eval A J v w (sourceTerms t)=0:=by
  rcases t with _|t
  · rfl
  rcases t with _|t
  · simpa [sourceTerms,eval,val,word,letter,Module.End.mul_apply,Module.End.one_apply,
      show (2:F)=-1 by decide,neg_one_smul,add_assoc] using h.source1
  rcases t with _|t
  · simpa [sourceTerms,eval,val,word,letter,Module.End.mul_apply,Module.End.one_apply,
      show (2:F)=-1 by decide,neg_one_smul,add_assoc] using h.source2
  · rfl

theorem row_sound {A J:Ew}{v w:W}(h:WordRel J A v w) (d:Desc):eval A J v w (row d)=0:=by
  cases d with
  | op t u s tag=>rw [row,eval_rowOp,op_eval_zero h,map_zero]
  | source t u=>rw [row,eval_rowPre,source_eval_zero h,map_zero]
  | A4 u s tag=>
    rw [row,eval_rowOp]
    simp [evalOp,word,letter,Module.End.mul_apply,Module.End.one_apply,h.A4]
  | A3w u=>
    rw [row,eval_rowPre]
    simp [eval,val,word,letter,Module.End.mul_apply,Module.End.one_apply,h.A3w]
  | none=>rfl

def descriptors : List Desc := [.op 0 [] [] false,
  .op 0 [] [] true,
  .op 0 [] [false] false,
  .op 0 [] [false] true,
  .op 0 [] [true] false,
  .op 0 [] [true] true,
  .op 0 [] [false,false] false,
  .op 0 [] [false,false] true,
  .op 0 [] [true,false] false,
  .op 0 [] [true,false] true,
  .op 0 [] [false,true] false,
  .op 0 [] [false,true] true,
  .op 0 [] [true,true] false,
  .op 0 [] [true,true] true,
  .op 0 [true] [] false,
  .op 0 [true] [] true,
  .op 0 [true] [false] false,
  .op 0 [true] [false] true,
  .op 0 [true] [true] false,
  .op 0 [true] [true] true,
  .op 0 [false,true] [] false,
  .op 0 [false,true] [] true,
  .op 0 [true,true] [] false,
  .op 0 [true,true] [] true,
  .op 1 [] [] false,
  .op 1 [] [] true,
  .op 1 [] [false] false,
  .op 1 [] [false] true,
  .op 1 [] [true] false,
  .op 1 [] [true] true,
  .op 1 [] [false,false] false,
  .op 1 [] [false,false] true,
  .op 1 [] [true,false] false,
  .op 1 [] [true,false] true,
  .op 1 [] [false,true] false,
  .op 1 [] [false,true] true,
  .op 1 [] [true,true] false,
  .op 1 [] [true,true] true,
  .op 1 [false] [] false,
  .op 1 [false] [] true,
  .op 1 [false] [false] false,
  .op 1 [false] [false] true,
  .op 1 [false] [true] false,
  .op 1 [false] [true] true,
  .op 1 [true] [] false,
  .op 1 [true] [] true,
  .op 1 [true] [false] false,
  .op 1 [true] [false] true,
  .op 1 [true] [true] false,
  .op 1 [true] [true] true,
  .op 1 [false,false] [] false,
  .op 1 [false,false] [] true,
  .op 1 [true,false] [] false,
  .op 1 [true,false] [] true,
  .op 1 [false,true] [] false,
  .op 1 [false,true] [] true,
  .op 1 [true,true] [] false,
  .op 1 [true,true] [] true,
  .op 2 [] [] false,
  .op 2 [] [] true,
  .op 2 [] [false] false,
  .op 2 [] [false] true,
  .op 2 [] [true] false,
  .op 2 [] [true] true,
  .op 2 [] [false,false] false,
  .op 2 [] [false,false] true,
  .op 2 [] [true,false] false,
  .op 2 [] [true,false] true,
  .op 2 [] [false,true] false,
  .op 2 [] [false,true] true,
  .op 2 [false] [] false,
  .op 2 [false] [] true,
  .op 2 [false] [false] false,
  .op 2 [false] [false] true,
  .op 2 [false] [true] false,
  .op 2 [false] [true] true,
  .op 2 [true] [] false,
  .op 2 [true] [] true,
  .op 2 [true] [false] false,
  .op 2 [true] [false] true,
  .op 2 [true] [true] false,
  .op 2 [true] [true] true,
  .op 2 [false,false] [] false,
  .op 2 [false,false] [] true,
  .op 2 [true,false] [] false,
  .op 2 [true,false] [] true,
  .op 2 [false,true] [] false,
  .op 2 [false,true] [] true,
  .source 1 [],
  .source 2 [],
  .source 1 [false],
  .source 2 [false],
  .source 1 [true],
  .source 2 [true],
  .source 1 [false,false],
  .source 2 [false,false],
  .source 1 [true,false],
  .source 2 [true,false],
  .source 1 [false,true],
  .source 2 [false,true],
  .source 1 [false,false,true],
  .source 2 [false,false,true],
  .A4 [] [] false,
  .A4 [] [] true,
  .A4 [] [false] false,
  .A4 [] [false] true,
  .A3w [],
  .A3w [false]]
def rows (i:Nat):Expr:=row (descriptors.getD i .none)

theorem rows_sound {A J:Ew}{v w:W}(h:WordRel J A v w) (i:Nat):
    eval A J v w (rows i)=0:=row_sound h _

def tailLong (p:Expr):Bool:=p.all (fun z=>decide (6≤z.1.1.length))

theorem tail_zero (A J:Ew) (v w:W) (P:Ew) (p:Expr) (h:tailLong p=true)
    (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
    (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):
    P (eval A J v w p)=0:=by
  induction p with
  | nil=>simp [eval]
  | cons z p ih=>
    rcases z with ⟨⟨l,t⟩,c⟩
    have hh:6≤l.length ∧ tailLong p=true:=by
      simpa [tailLong,List.all_cons,Bool.and_eq_true] using h
    have ht:P (val A J v w (l,t))=0:=by cases t <;> simp [val,hv _ hh.1,hw _ hh.1]
    rw [eval,map_add,map_smul,ht,smul_zero,ih hh.2,zero_add]

end P036F3EpsilonCert
