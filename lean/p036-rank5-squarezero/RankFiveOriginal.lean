import RankFiveSplitTransport

namespace RankFiveOriginal
open RankFiveBlockModel RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveGonshorFlag
open RankFiveSplitTransport
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W' : Type*} [AddCommGroup W'] [Module K W']

def Vproj : Space K W'→ₗ[K] W' :=
  (LinearMap.snd K K W').comp (LinearMap.snd K K (K×W'))

def tableData (m : RankFiveAmbientRank.Mul K (Space K W')) : Data K W' where
  a:=(m e e).2.1
  ε:=(m e n).2.1
  d0:=(m e e).2.2
  v:=(m e n).2.2
  w0:=(m n n).2.2
  A:=Vproj.comp ((m n).comp wL)
  B:=Vproj.comp ((m e).comp wL)

/-- Original structural assumptions: native commutative baric algebra,
chosen weight-one monogenic generator E, N=ker ω, W an E-stable
square-zero ideal containing N² and geometric codimension one in N.
No nilpotent pencil or dimension assumption on W. -/
structure Conditions (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K)
    (E N : V) (S : Submodule K V) : Prop where
  split : Split ω E N S
  comm : ∀x y,m x y=m y x
  baric : Baric m ω
  eStable : ∀x∈S,m E x∈S
  Nsquare : ∀x∈LinearMap.ker ω,∀y∈LinearMap.ker ω,m x y∈S
  Wsquare : ∀x∈S,∀y∈S,m x y=0
  gen : OriginalGenerated m E
  rank : RankAtMostFive m ω

theorem transported_table (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K)
    (E N : V) (S : Submodule K V) (h : Conditions m ω E N S) :
    let L:=splitEquiv ω E N S h.split
    let T:=transport m L
    Table T (tableData T) := by
  let L:=splitEquiv ω E N S h.split
  let T:=transport m L
  let d:=tableData T
  have he : L e=E:=splitEquiv_e ω E N S h.split
  have hn : L n=N:=splitEquiv_n ω E N S h.split
  have hw (w : S) : L (wIn w)=w.1:=splitEquiv_w ω E N S h.split w
  have hweight (x : Space K S) : ω (L x)=weight x:=split_weight ω E N S h.split x
  have hb : Baric T weight := by
    intro x y
    rw [←hweight (T x y),transport_apply m L,h.baric,hweight,hweight]
  have hW (x : Space K S) (hx : L x∈S) : x=wIn x.2.2 := by
    let z : S:=⟨L x,hx⟩
    have heq : x=wIn z:=L.injective (by rw [hw])
    rw [heq]
    rfl
  have hN : N∈LinearMap.ker ω:=h.split.weightN
  have hee : (T e e).1=1 := by
    have hh:=hb e e
    simpa [weight,e] using hh
  have hen : (T e n).1=0 := by
    have hh:=hb e n
    simpa [weight,e,n] using hh
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    apply L.injective
    rw [transport_apply m L,transport_apply m L,h.comm]
  · change T e e=(1,d.a,d.d0)
    ext <;> simp [d,tableData,hee]
  · change T e n=(0,d.ε,d.v)
    ext <;> simp [d,tableData,hen]
  · intro w
    have hmem : L (T e (wIn w))∈S := by
      rw [transport_apply m L,he,hw]
      exact h.eStable w.1 w.2
    simpa [d,tableData,Vproj,wL_apply] using hW (T e (wIn w)) hmem
  · have hmem : L (T n n)∈S := by
      rw [transport_apply m L,hn]
      exact h.Nsquare N hN N hN
    simpa [d,tableData] using hW (T n n) hmem
  · intro w
    have hmem : L (T n (wIn w))∈S := by
      rw [transport_apply m L,hn,hw]
      exact h.Nsquare N hN w.1 (h.split.Wker w.2)
    simpa [d,tableData,Vproj,wL_apply] using hW (T n (wIn w)) hmem
  · intro v w
    apply L.injective
    rw [transport_apply m L,hw,hw,map_zero]
    exact h.Wsquare v.1 v.2 w.1 w.2

/-- GeneticFlag is covariant under the actual algebra isomorphism
transported along L, with weight and original e preserved. -/
theorem genetic_transport (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K)
    (E : V) (L : Space K W' ≃ₗ[K] V)
    (he : L e=E) (hw : ∀x,ω (L x)=weight x)
    (h : GeneticFlag (transport m L) weight e) : GeneticFlag m ω E := by
  obtain ⟨hE,k,F,hzero,htop,hstep,hstable,hlower⟩:=h
  have hker : Submodule.map L.toLinearMap (LinearMap.ker weight)=LinearMap.ker ω := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change ω (L z)=0
      rw [hw]
      exact hz
    · intro hx
      let z:=L.symm x
      refine ⟨z,?_,L.apply_symm_apply x⟩
      change weight z=0
      rw [←hw z]
      simpa [z] using hx
  let G : ℕ→Submodule K V:=fun i=>Submodule.map L.toLinearMap (F i)
  refine ⟨?_,k,G,?_,?_,?_,?_,?_⟩
  · rw [←he,hw]
    exact hE
  · change Submodule.map L.toLinearMap (F 0)=⊥
    rw [hzero,Submodule.map_bot]
  · change Submodule.map L.toLinearMap (F k)=LinearMap.ker ω
    rw [htop,hker]
  · intro i hi
    obtain ⟨z,hz,hh⟩:=hstep i hi
    refine ⟨L z,?_,?_⟩
    · rintro ⟨u,hu,heq⟩
      exact hz ((L.injective heq) ▸ hu)
    · change Submodule.map L.toLinearMap (F (i+1))=
        Submodule.map L.toLinearMap (F i)⊔Submodule.span K {L z}
      rw [hh,Submodule.map_sup,Submodule.map_span]
      simp
  · intro i hi x hx
    obtain ⟨u,hu,rfl⟩:=hx
    refine ⟨transport m L e u,hstable i hi u hu,?_⟩
    change L (transport m L e u)=m E (L u)
    rw [transport_apply m L,he]
  · intro i hi x hx y hy
    obtain ⟨v,hv,rfl⟩:=hy
    let u:=L.symm x
    have hu : u∈LinearMap.ker weight := by
      change weight u=0
      rw [←hw u]
      simpa [u] using hx
    refine ⟨transport m L u v,hlower i hi u hu v hv,?_⟩
    change L (transport m L u v)=m x (L v)
    rw [transport_apply m L]
    simp [u]

/-- Algebraically closed base field, genuine arbitrary ambient V.
The extension from an arbitrary infinite K to its algebraic closure
is a separate coefficient-transport theorem, not an assumed axiom. -/
theorem original_rank_five_closed_field [IsAlgClosed K] [FiniteDimensional K V]
    (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K)
    (E N : V) (S : Submodule K V) (h : Conditions m ω E N S)
    (hTwo : (2:K)≠0) (hThree : (3:K)≠0) :
    GeneticFlag m ω E := by
  let L:=splitEquiv ω E N S h.split
  let T:=transport m L
  have he : L e=E:=splitEquiv_e ω E N S h.split
  have hw (x : Space K S) : ω (L x)=weight x:=split_weight ω E N S h.split x
  have ht : Table T (tableData T):=transported_table m ω E N S h
  have hg : Generated T:=transport_generated m E L he h.gen
  obtain ⟨r,hr,htrain⟩:=h.rank
  have hr' : RankAtMostFive T weight:=⟨r,hr,transport_train m ω L hw r htrain⟩
  have hf:=genetic_of_rank_five_table T (tableData T) ht hg hTwo hThree hr'
  exact genetic_transport m ω E L he hw hf

#print axioms transported_table
#print axioms genetic_transport
#print axioms original_rank_five_closed_field
end RankFiveOriginal
