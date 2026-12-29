import RankFiveFieldEmbedding
import RankFiveDimThreeOriginal
import Mathlib.LinearAlgebra.BilinearMap

namespace RankFiveFieldStructural
open RankFiveAmbientRank
open RankFiveFieldEmbedding RankFiveDimThreeOriginal
open scoped BigOperators
variable {K L V X Z:Type*} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup X] [Module L X]
  [AddCommGroup Z] [Module L Z]

/-- Bilinear closure of spans, using native span/comap rather than
introducing an extra closure or proof system. -/
theorem bilinear_span_mem (B:X →ₗ[L] X →ₗ[L] Z)
    (s t:Set X) (P:Submodule L Z)
    (h:∀x∈s,∀y∈t,B x y∈P) :
    ∀x∈Submodule.span L s,∀y∈Submodule.span L t,B x y∈P := by
  intro x hx y hy
  have h1:Submodule.span L s≤P.comap (B.flip y) := by
    apply Submodule.span_le.mpr
    intro a ha
    have h2:Submodule.span L t≤P.comap (B a) :=
      Submodule.span_le.mpr (fun b hb=>h a ha b hb)
    exact h2 hy
  exact h1 hx

/-- The multiplicative weight defect is a literal bilinear map, so
pointwise validity on the spanning original algebra suffices. -/
def baricDefect (M:Mul L X) (η:X→ₗ[L] L) : X→ₗ[L] X→ₗ[L] L where
  toFun x:=by
    refine {toFun:=fun y=>η (M x y)-η x*η y, map_add':=?_, map_smul':=?_}
    · intro y z; simp [map_add,mul_add] <;> ring
    · intro a y; simp [map_smul,smul_eq_mul] <;> ring
  map_add':=by
    intro x y; apply LinearMap.ext; intro z
    simp [map_add,add_mul,LinearMap.add_apply] <;> ring
  map_smul':=by
    intro a x; apply LinearMap.ext; intro z
    simp [map_smul,smul_eq_mul,LinearMap.smul_apply] <;> ring

theorem extension_comm (m:Mul K V) (M:Mul L X)
    (φ:K→+*L) (j:V→ₛₗ[φ]X) (hspan:Submodule.span L (Set.range j)=⊤)
    (hm:∀x y,m x y=m y x) (hj:∀x y,j (m x y)=M (j x) (j y)) :
    ∀x y,M x y=M y x := by
  have hbase:∀x∈Set.range j,∀y∈Set.range j,(M-M.flip) x y∈(⊥:Submodule L X) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    change M (j u) (j v)-M (j v) (j u)=0
    rw [←hj,←hj,hm u v,sub_self]
  intro x y
  have hh:=bilinear_span_mem (M-M.flip) _ _ ⊥ hbase x
    (by rw [hspan]; exact Submodule.mem_top) y (by rw [hspan]; exact Submodule.mem_top)
  exact sub_eq_zero.mp hh

theorem extension_baric (m:Mul K V) (ω:V→ₗ[K] K)
    (M:Mul L X) (η:X→ₗ[L] L) (φ:K→+*L) (j:V→ₛₗ[φ]X)
    (hspan:Submodule.span L (Set.range j)=⊤)
    (hb:Baric m ω) (hj:∀x y,j (m x y)=M (j x) (j y))
    (hw:∀x,η (j x)=φ (ω x)) :
    Baric M η := by
  have hbase:∀x∈Set.range j,∀y∈Set.range j,baricDefect M η x y∈(⊥:Submodule L L) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    change η (M (j u) (j v))-η (j u)*η (j v)=0
    rw [←hj,hw,hb,hw,hw,map_mul,sub_self]
  intro x y
  exact sub_eq_zero.mp (bilinear_span_mem (baricDefect M η) _ _ ⊥ hbase x
    (by rw [hspan]; exact Submodule.mem_top) y (by rw [hspan]; exact Submodule.mem_top))

theorem extension_generated (m:Mul K V) (M:Mul L X)
    (φ:K→+*L) (j:V→ₛₗ[φ]X) (e:V) (hspan:Submodule.span L (Set.range j)=⊤)
    (hg:RankFiveDimThreeAmbient.Generated m e)
    (hj:∀x y,j (m x y)=M (j x) (j y)) :
    RankFiveDimThreeAmbient.Generated M (j e) := by
  intro P he hp
  let T:=P.comap j
  have hT:T=⊤ := hg T he (fun x hx y hy=>by
    change j (m x y)∈P
    rw [hj]
    exact hp (j x) hx (j y) hy)
  apply top_unique
  rw [←hspan]
  apply Submodule.span_le.mpr
  rintro x ⟨v,rfl⟩
  have hv:v∈T:=by rw [hT]; exact Submodule.mem_top
  exact hv

def jN (ω:V→ₗ[K] K) (φ:K→+*L) (j:V→ₛₗ[φ]X) :
    LinearMap.ker ω→ₛₗ[φ]X:=j.comp (LinearMap.ker ω).subtype
def jW (ω:V→ₗ[K] K) (S:Submodule K (LinearMap.ker ω))
    (φ:K→+*L) (j:V→ₛₗ[φ]X) : S→ₛₗ[φ]X:=(jN ω φ j).comp S.subtype

/-- Exactly the weight-zero kernel of the scalar extension is the
L-span of embedded original weight-zero vectors. No dimension or
flatness theorem is assumed. -/
theorem kernel_span (ω:V→ₗ[K] K) (η:X→ₗ[L] L)
    (φ:K→+*L) (j:V→ₛₗ[φ]X) (e:V)
    (he:ω e=1) (hspan:Submodule.span L (Set.range j)=⊤)
    (hw:∀x,η (j x)=φ (ω x)) :
    Submodule.span L (Set.range (jN ω φ j))=LinearMap.ker η := by
  let N:=Submodule.span L (Set.range (jN ω φ j))
  have hn:N≤LinearMap.ker η := by
    apply Submodule.span_le.mpr
    rintro x ⟨v,rfl⟩
    change η (j v.1)=0
    rw [hw,show ω v.1=0 from v.2,map_zero]
  have hse:N⊔Submodule.span L {j e}=⊤ := by
    apply top_unique
    rw [←hspan]
    apply Submodule.span_le.mpr
    rintro x ⟨v,rfl⟩
    let w:LinearMap.ker ω:=⟨v-ω v • e,by simp [map_sub,map_smul,he,smul_eq_mul]⟩
    refine Submodule.mem_sup.mpr ⟨jN ω φ j w,Submodule.subset_span ⟨w,rfl⟩,
      φ (ω v) • j e,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,?_⟩
    change j (v-ω v • e)+φ (ω v) • j e=j v
    simp [map_sub,map_smulₛₗ]
  apply le_antisymm hn
  intro x hx
  have hh:x∈N⊔Submodule.span L {j e}:=by rw [hse]; exact Submodule.mem_top
  obtain ⟨v,hv,w,hw',rfl⟩:=Submodule.mem_sup.mp hh
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hw'
  have hv0:η v=0:=hn hv
  have hc:c=0 := by
    change η (v+c • j e)=0 at hx
    simpa [map_add,map_smul,smul_eq_mul,hv0,hw,he] using hx
  simpa [hc] using hv

def extendedW (ω:V→ₗ[K] K) (S:Submodule K (LinearMap.ker ω))
    (η:X→ₗ[L] L) (φ:K→+*L) (j:V→ₛₗ[φ]X) : Submodule L (LinearMap.ker η) :=
  (Submodule.span L (Set.range (jW ω S φ j))).comap (LinearMap.ker η).subtype

theorem W_span_le_kernel (ω:V→ₗ[K] K) (S:Submodule K (LinearMap.ker ω))
    (η:X→ₗ[L] L) (φ:K→+*L) (j:V→ₛₗ[φ]X)
    (hw:∀x,η (j x)=φ (ω x)) :
    Submodule.span L (Set.range (jW ω S φ j))≤LinearMap.ker η := by
  apply Submodule.span_le.mpr
  rintro x ⟨v,rfl⟩
  change η (j v.1.1)=0
  rw [hw,show ω v.1.1=0 from v.1.2,map_zero]

theorem extendedW_dim [FiniteDimensional K V] [FiniteDimensional L X]
    (ω:V→ₗ[K] K) (S:Submodule K (LinearMap.ker ω))
    (η:X→ₗ[L] L) (φ:K→+*L) (j:V→ₛₗ[φ]X)
    (hw:∀x,η (j x)=φ (ω x)) :
    Module.finrank L (extendedW ω S η φ j)≤Module.finrank K S := by
  let P:=Submodule.span L (Set.range (jW ω S φ j))
  let b:=Module.finBasis K S
  have hp:P=Submodule.span L (Set.range (fun i=>jW ω S φ j (b i))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨w,rfl⟩
      rw [←b.sum_repr w,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      exact Submodule.subset_span ⟨b i,rfl⟩
  have hd:Module.finrank L P≤Module.finrank K S := by
    rw [hp]
    change Set.finrank L (Set.range (fun i=>jW ω S φ j (b i)))≤Module.finrank K S
    simpa [b] using (finrank_range_le_card (R:=L) (fun i=>jW ω S φ j (b i)))
  have hP:P≤LinearMap.ker η:=W_span_le_kernel ω S η φ j hw
  have he:Module.finrank L (extendedW ω S η φ j)=Module.finrank L P :=
    (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  rw [he]
  exact hd

/-- Preserve all original structural assumptions, not just the rank
identity. The actual weight-zero square and stable ideal are tested
via the native span of original vectors. -/
theorem structural_extension (m:Mul K V) (ω:V→ₗ[K] K) (e:V)
    (S:Submodule K (LinearMap.ker ω)) (h:RankFiveDimThreeOriginal.Conditions m ω e S)
    (M:Mul L X) (η:X→ₗ[L] L) (φ:K→+*L) (j:V→ₛₗ[φ]X)
    (hspan:Submodule.span L (Set.range j)=⊤)
    (hj:∀x y,j (m x y)=M (j x) (j y))
    (hw:∀x,η (j x)=φ (ω x)) (hr:RankAtMostFive M η) :
    RankFiveDimThreeOriginal.Conditions M η (j e) (extendedW ω S η φ j) := by
  let P:=Submodule.span L (Set.range (jW ω S φ j))
  have hP:P≤LinearMap.ker η:=W_span_le_kernel ω S η φ j hw
  have hN:=kernel_span ω η φ j e h.weight_e hspan hw
  have hstable:P≤P.comap (M (j e)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w,rfl⟩
    obtain ⟨v,hv⟩:=h.stable w
    change M (j e) (j w.1.1)∈P
    rw [←hj,hv]
    exact Submodule.subset_span ⟨v,rfl⟩
  have hsq:∀x∈Set.range (jN ω φ j),∀y∈Set.range (jN ω φ j),M x y∈P := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    obtain ⟨w,hh⟩:=h.nsquare u v
    change M (j u.1) (j v.1)∈P
    rw [←hj,hh]
    exact Submodule.subset_span ⟨w,rfl⟩
  have hzero:∀x∈Set.range (jW ω S φ j),∀y∈Set.range (jW ω S φ j),
      M x y∈(⊥:Submodule L X) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    change M (j u.1.1) (j v.1.1)=0
    rw [←hj,h.wsquare,map_zero]
  refine ⟨by rw [hw,h.weight_e,map_one],extension_comm m M φ j hspan h.comm hj,
    extension_baric m ω M η φ j hspan h.baric hj hw,?_,?_,?_,
    extension_generated m M φ j e hspan h.gen hj,hr⟩
  · intro w
    have hmem:w.1.1∈P:=w.2
    have hh:M (j e) w.1.1∈P:=hstable hmem
    let v:LinearMap.ker η:=⟨M (j e) w.1.1,hP hh⟩
    exact ⟨⟨v,hh⟩,rfl⟩
  · intro x y
    have hx:x.1∈Submodule.span L (Set.range (jN ω φ j)):=by rw [hN]; exact x.2
    have hy:y.1∈Submodule.span L (Set.range (jN ω φ j)):=by rw [hN]; exact y.2
    have hh:=bilinear_span_mem M _ _ P hsq x.1 hx y.1 hy
    let v:LinearMap.ker η:=⟨M x.1 y.1,hP hh⟩
    exact ⟨⟨v,hh⟩,rfl⟩
  · intro v w
    exact bilinear_span_mem M _ _ ⊥ hzero v.1.1 v.2 w.1.1 w.2

#print axioms bilinear_span_mem
#print axioms extension_generated
#print axioms kernel_span
#print axioms extendedW_dim
#print axioms structural_extension
end RankFiveFieldStructural
