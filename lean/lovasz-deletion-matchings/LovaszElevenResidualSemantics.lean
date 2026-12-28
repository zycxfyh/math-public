import LovaszElevenAltSemantics
namespace LovaszMin.ElevenResidualSemantics
open ElevenCount ElevenParity ElevenNormalized ElevenMasks ElevenFiniteSemantics ElevenPackedGroup ElevenAltSemantics

structure AvoidCase where
  x : W
  y : W
  a : W
  b : W
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  deriving Inhabited
structure Residual where
  ai : Nat
  bi : Nat
  degs : Array Nat
  cases : Array AvoidCase
  deriving Inhabited

def checkAvoid (G:Graph 11)(s:Bool)(c:AvoidCase) : Bool :=
  G.adj c.a c.b &&
    let H:=removeEdge G c.a c.b
    matchingB H (some (root s true)) (mateAt c.m0) &&
    matchingB H (some (root s false)) (mateAt c.m1) &&
    matchingB H (some c.x) (mateAt c.m2) && matchingB H (some c.y) (mateAt c.m3)

def validRoots (s:Bool)(ds:Array Nat)(x y:W) : Bool :=
  decide (x<y∧x≠root s true∧x≠root s false∧y≠root s true∧y≠root s false∧ds[x.val]!≤3∧ds[y.val]!≤3) &&
    (List.finRange 11).all (fun v=>decide ((v≠root s true∧v≠root s false∧ds[v.val]! == 2)→v=x∨v=y))

def checkResidual (s p:Bool)(A B:Table)(R:Residual) : Bool :=
  decide (R.ai<A.good.size∧R.bi<B.good.size∧R.degs.size=11) &&
  let G:=concrete s p (A.entry R.ai).mask (B.entry R.bi).mask
  ((List.finRange 11).all (fun v=>R.degs[v.val]! == degree G v)) &&
  ((List.finRange 11).all (fun x=>(List.finRange 11).all (fun y=>
    if validRoots s R.degs x y then R.cases.toList.any (fun e=>e.x==x&&e.y==y) else true))) &&
  (R.cases.toList.all (checkAvoid G s))

theorem avoid_reject {s p:Bool}{G:Graph 11}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M)
    {c:AvoidCase}(hx:c.x=r 2)(hy:c.y=r 3)(hc:checkAvoid G s c=true) : False := by
  simp only [checkAvoid,Bool.and_eq_true] at hc
  obtain ⟨he,⟨⟨h0,h1⟩,h2⟩,h3⟩:=hc
  obtain ⟨i,hi⟩:=h.minimal c.a c.b he
  apply hi
  fin_cases i
  · exact ⟨mateAt c.m0,by simpa [Function.comp_def,h.start] using (matchingB_iff _ _ _).mp h0⟩
  · exact ⟨mateAt c.m1,by simpa [Function.comp_def,h.finalRoot] using (matchingB_iff _ _ _).mp h1⟩
  · exact ⟨mateAt c.m2,by simpa [Function.comp_def,hx] using (matchingB_iff _ _ _).mp h2⟩
  · exact ⟨mateAt c.m3,by simpa [Function.comp_def,hy] using (matchingB_iff _ _ _).mp h3⟩

theorem valid_roots_actual {s p:Bool}{G:Graph 11}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M)
    {ds:Array Nat}(hd:∀ v:W,ds[v.val]! =degree G v) : validRoots s ds (r 2) (r 3)=true := by
  have hn (i j:Test)(hij:i≠j):r i≠r j:=fun he=>hij (h.roots he)
  have h20:r 2≠root s true:=by rw [←h.start];exact hn _ _ (by decide)
  have h21:r 2≠root s false:=by rw [←h.finalRoot];exact hn _ _ (by decide)
  have h30:r 3≠root s true:=by rw [←h.start];exact hn _ _ (by decide)
  have h31:r 3≠root s false:=by rw [←h.finalRoot];exact hn _ _ (by decide)
  simp only [validRoots,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies]
  refine ⟨⟨h.otherOrder,h20,h21,h30,h31,by rw [hd];exact h.degreeRoot 2,by rw [hd];exact h.degreeRoot 3⟩,?_⟩
  intro v hv
  obtain ⟨h0,h1,hcnt⟩:=hv
  have hdeg:degree G v=2:=by simpa [hd] using hcnt
  have he:v∈lowVertices G s:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0,h1,hdeg⟩
  exact (by simpa using low_covered h he)

theorem residual_reject {s p:Bool}{A B:Table}{R:Residual}{G:Graph 11}{r:Test→W}{M:Test→W→W}
    (h:Normalized s p G r M)(he:G=concrete s p (A.entry R.ai).mask (B.entry R.bi).mask)
    (hc:checkResidual s p A B R=true) : False := by
  simp only [checkResidual,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq] at hc
  obtain ⟨_,⟨hdeg,hroots⟩,hcases⟩:=hc
  have hd(v:W):R.degs[v.val]! =degree G v:=by rw [he];exact hdeg v
  have hr:=valid_roots_actual h hd
  have hrow:=hroots (r 2) (r 3)
  simp only [hr,if_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hrow
  obtain ⟨c,hC,hx,hy⟩:=hrow
  have hcase:=hcases c hC
  exact avoid_reject h hx hy (by simpa [he] using hcase)

#print axioms avoid_reject
#print axioms valid_roots_actual
#print axioms residual_reject
end LovaszMin.ElevenResidualSemantics
