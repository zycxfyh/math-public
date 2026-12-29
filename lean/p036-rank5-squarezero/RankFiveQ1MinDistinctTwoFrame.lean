import RankFiveQ1MinDistinctRestricted
import RankFiveQ1MinDistinctRankLine

noncomputable section
namespace RankFiveQ1MinDistinctTwoFrame
open RankFiveQ1MinProbe RankFiveQ1MinDistinctRankLine RankFiveQ1MinDistinctFrame
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Native exact basis of a two-dimensional eigenspace, with u,t
independent because the nilpotent diagonal sends u to t≠0 and t to0. -/
theorem span_pair [FiniteDimensional K W](X:E)(u t:W)(ht:t≠0)(hu:X u=t)(hX:X t=0)
    (hd:Module.finrank K W≤2):∀x:W,∃a b:K,x=a • u+b • t:=by
  let vec:Fin 2→W:=![u,t]
  let prs:Fin 2→W→ₗ[K]W:=![X,1]
  have li:LinearIndependent K vec:=by
    apply triangular vec prs
    · intro i; fin_cases i
      · change X u≠0;rw [hu];exact ht
      · exact ht
    · intro i j hij;fin_cases i <;> fin_cases j <;> simp at hij
      exact hX
  have hh:=li.fintype_card_le_finrank
  simp at hh
  have eq:Fintype.card (Fin 2)=Module.finrank K W:=by simp;omega
  let b:=basisOfLinearIndependentOfCardEqFinrank li eq
  have hb:(b:Fin 2→W)=vec:=coe_basisOfLinearIndependentOfCardEqFinrank li eq
  intro x
  refine ⟨b.repr x 0,b.repr x 1,?_⟩
  have he:=b.sum_repr x
  rw [Fin.sum_univ_two] at he
  change (b.repr x 0) • (b:Fin 2→W) 0+(b.repr x 1) • (b:Fin 2→W) 1=x at he
  rw [hb] at he
  exact he.symm

/-- A nilpotent nonzero diagonal on the two-dimensional r-eigenspace
gives both the u,t frame and the line for the off-diagonal U from Q.
The latter follows from XU=0, not from a rank guess. -/
theorem two_frame [FiniteDimensional K W](P Q J A:E)(hp:P*P=P)(hPQ:P*Q=0)
    (hj:J*P=P*J)(u:W)(hu:P u=u)(hJu:J u=0)(ht:P (A u)≠0)
    (hA:∀x,J (A x)=0)(hJQ:∀x,J (Q x)=0)
    (hX:∀x,J x=0→P (A (P (A x)))=0)
    (hd:Module.finrank K ↥(LinearMap.range P⊓LinearMap.ker J)≤2):
    (∀x,P x=x→J x=0→∃a b:K,x=a • u+b • P (A u))∧
    (∀x,P (A (Q x))∈Submodule.span K {P (A u)}):=by
  let S:=LinearMap.range P⊓LinearMap.ker J
  have hS:∀x∈S,(P*A) x∈S:=by
    intro x hx
    refine ⟨⟨A x,rfl⟩,?_⟩
    change J (P (A x))=0
    rw [show J (P (A x))=P (J (A x)) from congrArg (fun f:E=>f (A x)) hj,hA,map_zero]
  let X:Module.End K S:=(P*A).restrict hS
  let us:S:=⟨u,⟨⟨u,hu⟩,hJu⟩⟩
  let ts:=X us
  have htS:ts≠0:=by intro h;apply ht;exact congrArg Subtype.val h
  have hXt:X ts=0:=by apply Subtype.val_injective;exact hX u hJu
  have Xnon:X≠0:=by intro h;apply htS;change X us=0;rw [h,LinearMap.zero_apply]
  have hker:=kernel_line_of_nonzero X hd Xnon ts htS hXt
  constructor
  · intro x hpx hjx
    let xs:S:=⟨x,⟨⟨x,hpx⟩,hjx⟩⟩
    obtain ⟨a,b,he⟩:=span_pair X us ts htS rfl hXt hd xs
    exact ⟨a,b,congrArg Subtype.val he⟩
  · intro x
    have hy:P (A (Q x))∈S:=by
      refine ⟨⟨A (Q x),rfl⟩,?_⟩
      change J (P (A (Q x)))=0
      rw [show J (P (A (Q x)))=P (J (A (Q x))) from congrArg (fun f:E=>f (A (Q x))) hj,hA,map_zero]
    let y:S:=⟨P (A (Q x)),hy⟩
    have hyK:y∈LinearMap.ker X:=by
      change X y=0;apply Subtype.val_injective
      exact hX (Q x) (hJQ x)
    rw [hker] at hyK
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hyK
    exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩

#print axioms span_pair
#print axioms two_frame
end RankFiveQ1MinDistinctTwoFrame