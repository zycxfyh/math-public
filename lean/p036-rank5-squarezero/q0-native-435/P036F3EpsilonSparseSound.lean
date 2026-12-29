import P036F3EpsilonWordRel
/- UNCOMPILED. Small native word-linear-combination soundness lemma.
   This is not a solver or search procedure. Keys are the existing native
   List Bool words with a v/w tag; coefficients are literal F3. -/
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
abbrev Key := List Bool × Bool
abbrev Expr := List (Key × F)

variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

def val (A J:Ew) (v w:W) (k:Key):W:=word A J k.1 (if k.2 then w else v)
def eval (A J:Ew) (v w:W):Expr→W
  | []=>0
  | (k,c)::p=>c • val A J v w k+eval A J v w p

def insert (k:Key) (a:F):Expr→Expr
  | []=>if a=0 then [] else [(k,a)]
  | (j,b)::p=>if k=j then
      if a+b=0 then p else (j,a+b)::p
    else (j,b)::insert k a p

def norm : Expr→Expr
  | []=>[]
  | (k,c)::p=>insert k c (norm p)

def scale (a:F) (p:Expr):Expr:=p.map (fun (k,c)=>(k,a*c))
def neg (p:Expr):Expr:=scale (-1) p

theorem eval_append (A J:Ew) (v w:W) (p q:Expr):
    eval A J v w (p++q)=eval A J v w p+eval A J v w q:=by
  induction p with
  | nil=>simp [eval]
  | cons z p ih=>rcases z with ⟨k,a⟩; simp [eval,ih,add_assoc]

theorem eval_scale (A J:Ew) (v w:W) (a:F) (p:Expr):
    eval A J v w (scale a p)=a • eval A J v w p:=by
  induction p with
  | nil=>simp [scale,eval]
  | cons z p ih=>
    rcases z with ⟨k,c⟩
    simp only [scale] at ih
    simp [scale,eval,ih,smul_add,smul_smul]

theorem eval_neg (A J:Ew) (v w:W) (p:Expr):
    eval A J v w (neg p)= -eval A J v w p:=by
  rw [neg,eval_scale,neg_one_smul]

theorem eval_insert (A J:Ew) (v w:W) (k:Key) (a:F) (p:Expr):
    eval A J v w (insert k a p)=a • val A J v w k+eval A J v w p:=by
  induction p with
  | nil=>
    by_cases h:a=0 <;> simp [insert,eval,h]
  | cons z p ih=>
    rcases z with ⟨j,b⟩
    by_cases h:k=j
    · subst j
      by_cases h0:a+b=0
      · simp only [insert,if_pos rfl,if_pos h0,eval]
        calc eval A J v w p=(a+b) • val A J v w k+eval A J v w p:=by rw [h0,zero_smul,zero_add]
             _= _:=by rw [add_smul,add_assoc]
      · simp [insert,h0,eval,add_smul,add_assoc]
    · simp only [insert,if_neg h,eval,ih]; abel

theorem eval_norm (A J:Ew) (v w:W) (p:Expr):
    eval A J v w (norm p)=eval A J v w p:=by
  induction p with
  | nil=>rfl
  | cons z p ih=>rcases z with ⟨k,a⟩; simp [norm,eval_insert,eval,ih]

theorem empty_sound (A J:Ew) (v w:W) (p:Expr)
    (h:(norm p).isEmpty=true):eval A J v w p=0:=by
  have hn:norm p=[]:=by
    cases he:norm p <;> simp [he] at h ⊢
  rw [←eval_norm,hn]; rfl

abbrev OpPoly := List (List Bool × F)

def evalOp (A J:Ew) (x:W):OpPoly→W
  | []=>0
  | (l,c)::p=>c • word A J l x+evalOp A J x p

-- Native word append is the established P10 lemma.
def rowOp (u s:List Bool) (tag:Bool) (p:OpPoly):Expr:=
  p.map (fun (l,c)=>((u++l++s,tag),c))
def rowPre (u:List Bool) (p:Expr):Expr:=
  p.map (fun (k,c)=>((u++k.1,k.2),c))

theorem eval_rowOp (A J:Ew) (v w:W) (u s:List Bool) (tag:Bool) (p:OpPoly):
    eval A J v w (rowOp u s tag p)=
      word A J u (evalOp A J (word A J s (if tag then w else v)) p):=by
  induction p with
  | nil=>simp [rowOp,eval,evalOp]
  | cons z p ih=>
    rcases z with ⟨l,c⟩
    simp only [rowOp,List.append_assoc] at ih
    simp [rowOp,eval,evalOp,val,word_append,Module.End.mul_apply,
      map_smul,map_add,ih]

theorem eval_rowPre (A J:Ew) (v w:W) (u:List Bool) (p:Expr):
    eval A J v w (rowPre u p)=word A J u (eval A J v w p):=by
  induction p with
  | nil=>simp [rowPre,eval]
  | cons z p ih=>
    rcases z with ⟨k,c⟩
    simp only [rowPre] at ih
    simp [rowPre,eval,val,word_append,Module.End.mul_apply,map_smul,map_add,ih]

inductive Desc where
  | op (t:Nat) (u s:List Bool) (tag:Bool)
  | source (t:Nat) (u:List Bool)
  | A4 (u s:List Bool) (tag:Bool)
  | A3w (u:List Bool)
  | none
  deriving DecidableEq

def comb (rows:Nat→Expr):List (Nat×F)→Expr
  | []=>[]
  | (i,a)::cs=>scale a (rows i)++comb rows cs

theorem eval_comb (A J:Ew) (v w:W) (rows:Nat→Expr)
    (h:∀i,eval A J v w (rows i)=0) (cs:List (Nat×F)):
    eval A J v w (comb rows cs)=0:=by
  induction cs with
  | nil=>rfl
  | cons z cs ih=>rcases z with ⟨i,a⟩; simp [comb,eval_append,eval_scale,h,ih]

structure Cert where
  goal:Expr
  coeffs:List (Nat×F)
  tail:Expr

def good (rows:Nat→Expr) (c:Cert):Bool:=
  (norm (c.goal++neg (comb rows c.coeffs)++neg c.tail)).isEmpty

theorem cert_sound (A J:Ew) (v w:W) (rows:Nat→Expr)
    (h:∀i,eval A J v w (rows i)=0) (c:Cert) (hc:good rows c=true):
    eval A J v w c.goal=eval A J v w c.tail:=by
  have hh:=empty_sound A J v w _ hc
  rw [List.append_assoc,eval_append,eval_append,eval_neg,eval_comb A J v w rows h,
    eval_neg,neg_zero,zero_add] at hh
  exact eq_neg_of_add_eq_zero_left hh |>.trans (neg_neg _)

end P036F3EpsilonCert
