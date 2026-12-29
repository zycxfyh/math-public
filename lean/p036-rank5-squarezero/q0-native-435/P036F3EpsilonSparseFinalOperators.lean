import P036F3EpsilonSparseRows
/- UNCOMPILED. Compact symbolic evaluation of the LAST eight frozen
   certificate targets, avoiding dense expansion or a polynomial solver.
   The data checker still verifies the exact sparse 72 identities. -/
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

def opScale (a:F) (p:OpPoly):OpPoly:=p.map (fun (l,c)=>(l,a*c))
def opPre (u:List Bool) (p:OpPoly):OpPoly:=p.map (fun (l,c)=>(u++l,c))
def opMul (p q:OpPoly):OpPoly:=
  p.flatMap (fun (l,c)=>opScale c (opPre l q))

def opPow (p:OpPoly):Nat→OpPoly
  | 0=>[([],1)]
  | n+1=>opMul p (opPow p n)

def act (p:OpPoly) (q:Expr):Expr:=
  p.flatMap (fun (l,c)=>scale c (rowPre l q))

theorem evOp_append (A J:Ew) (x:W) (p q:OpPoly):
    evalOp A J x (p++q)=evalOp A J x p+evalOp A J x q:=by
  induction p with
  | nil=>simp [evalOp]
  | cons z p ih=>rcases z with ⟨l,c⟩; simp [evalOp,ih,add_assoc]

theorem evOp_scale (A J:Ew) (x:W) (a:F) (p:OpPoly):
    evalOp A J x (opScale a p)=a • evalOp A J x p:=by
  induction p with
  | nil=>simp [opScale,evalOp]
  | cons z p ih=>rcases z with ⟨l,c⟩; simp only [opScale] at ih; simp [opScale,evalOp,ih,smul_smul,smul_add]

theorem evOp_pre (A J:Ew) (x:W) (u:List Bool) (p:OpPoly):
    evalOp A J x (opPre u p)=word A J u (evalOp A J x p):=by
  induction p with
  | nil=>simp [opPre,evalOp]
  | cons z p ih=>
    rcases z with ⟨l,c⟩
    simp only [opPre] at ih
    simp [opPre,evalOp,ih,word_append,Module.End.mul_apply,map_add,map_smul]

theorem evOp_mul (A J:Ew) (x:W) (p q:OpPoly):
    evalOp A J x (opMul p q)=evalOp A J (evalOp A J x q) p:=by
  induction p with
  | nil=>rfl
  | cons z p ih=>
    rcases z with ⟨l,c⟩
    simp only [opMul] at ih
    simp [opMul,evalOp,evOp_append,evOp_scale,evOp_pre,ih]

theorem ev_act (A J:Ew) (v w:W) (p:OpPoly) (q:Expr):
    eval A J v w (act p q)=evalOp A J (eval A J v w q) p:=by
  induction p with
  | nil=>rfl
  | cons z p ih=>
    rcases z with ⟨l,c⟩
    simp only [act] at ih
    simp [act,evalOp,eval_append,eval_scale,eval_rowPre,ih]

def trunc (p:Expr):Expr:=p.filter (fun z=>decide (z.1.1.length≤5))

theorem eval_trunc (A J:Ew) (v w:W) (p:Expr)
    (hv:∀l:List Bool,6≤l.length→word A J l v=0)
    (hw:∀l:List Bool,6≤l.length→word A J l w=0):
    eval A J v w (trunc p)=eval A J v w p:=by
  induction p with
  | nil=>rfl
  | cons z p ih=>
    rcases z with ⟨⟨l,t⟩,a⟩
    simp only [trunc] at ih
    by_cases hl:l.length≤5
    · simp [trunc,hl,eval,ih]
    · have hn:6≤l.length:=by omega
      have hh:val A J v w (l,t)=0:=by cases t <;> simp [val,hv _ hn,hw _ hn]
      simp [trunc,hl,eval,hh,ih]

def Cpoly (u:F):OpPoly:=[([false],2),([false,false],1),([false,true],u),
    ([true,false],-u),([true,true],-u*u)]

def dpoly (u:F):Expr:=[(([],false),2*u),(([false],false),u),
    (([true],false),-u*u),(([false],true),-u*u),(([true],true),u*u*u)]

def Cop (J A:Ew) (u:F):Ew:=(1+J-u • A)*(1+J+u • A)-1

theorem eval_C (A J:Ew) (u:F) (x:W):
    evalOp A J x (Cpoly u)=Cop J A u x:=by
  simp [Cpoly,Cop,evalOp,word,letter,Module.End.mul_apply,Module.End.one_apply,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_sub,map_smul]
    <;> module

theorem eval_Cpow (A J:Ew) (u:F) (n:Nat) (x:W):
    evalOp A J x (opPow (Cpoly u) n)=((Cop J A u)^n) x:=by
  induction n with
  | zero=>simp [opPow,evalOp,word,Module.End.one_apply]
  | succ n ih=>rw [opPow,evOp_mul,eval_C,ih,pow_succ',Module.End.mul_apply]

def C4goal (u:F) (tag:Bool):Expr:=trunc (act (opPow (Cpoly u) 4) [(([],tag),1)])
def C3dgoal (u:F):Expr:=trunc (act (opPow (Cpoly u) 3) (dpoly u))

theorem C4goal_sound (A J:Ew) (v w:W) (u:F) (tag:Bool)
    (hv:∀l:List Bool,6≤l.length→word A J l v=0)
    (hw:∀l:List Bool,6≤l.length→word A J l w=0):
    eval A J v w (C4goal u tag)= ((Cop J A u)^4) (if tag then w else v):=by
  rw [C4goal,eval_trunc A J v w _ hv hw,ev_act,eval_Cpow]
  simp [eval,val,word,Module.End.one_apply]

theorem C3dgoal_sound (A J:Ew) (v w:W) (u:F)
    (hv:∀l:List Bool,6≤l.length→word A J l v=0)
    (hw:∀l:List Bool,6≤l.length→word A J l w=0):
    eval A J v w (C3dgoal u)=((Cop J A u)^3) (eval A J v w (dpoly u)):=by
  rw [C3dgoal,eval_trunc A J v w _ hv hw,ev_act,eval_Cpow]

end P036F3EpsilonCert
