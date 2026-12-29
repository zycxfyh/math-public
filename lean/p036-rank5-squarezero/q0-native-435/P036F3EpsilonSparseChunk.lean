import P036F3EpsilonSparseRows
/- Exact list normalization factoring. The original good predicate and
   certificate soundness remain unchanged. Every accumulator state is
   verified by ordinary decide, never trusted from a producer. -/
namespace P036F3EpsilonCert
open P036F3PointwiseCert

def push : Expr→Expr→Expr
  | [], q=>q
  | (k,a)::p,q=>insert k a (push p q)

theorem norm_append_push (p q:Expr):norm (p++q)=push p (norm q):=by
  induction p with
  | nil=>rfl
  | cons z p ih=>rcases z with ⟨k,c⟩;simp [norm,push,ih]

theorem push_append (p q r:Expr):push (p++q) r=push p (push q r):=by
  induction p with
  | nil=>rfl
  | cons z p ih=>rcases z with ⟨k,c⟩;simp [push,ih]

theorem comb_append (rows:Nat→Expr) (p q:List (Nat×F)):
    comb rows (p++q)=comb rows p++comb rows q:=by
  induction p with
  | nil=>rfl
  | cons z p ih=>rcases z with ⟨i,c⟩;simp [comb,ih,List.append_assoc]

theorem neg_append (p q:Expr):neg (p++q)=neg p++neg q:=by
  simp [neg,scale,List.map_append]

theorem good_of_push (rows:Nat→Expr) (c:Cert)
    (h:push c.goal (push (neg (comb rows c.coeffs)) (norm (neg c.tail)))=[]):
    good rows c=true:=by
  unfold good
  rw [List.append_assoc,norm_append_push,norm_append_push,h]
  rfl

#print axioms good_of_push
end P036F3EpsilonCert
