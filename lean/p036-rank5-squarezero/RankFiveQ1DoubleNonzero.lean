import RankFiveQ1RestrictedCoefficients
import RankFiveFullFlag

noncomputable section
namespace RankFiveQ1DoubleNonzero
open RankFiveFullFlag RankFiveAffineRelation RankFiveInvariantTransfer
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

theorem square_nil_lowers_step (N:Module.End K W) (S:Submodule K W) (z:W)
    (hz:z∉S) (hS:∀x∈S,N x∈S)
    (hn:∀x,N (N x)=0) (hNz:N z∈S⊔Submodule.span K {z}) : N z∈S := by
  obtain ⟨u,hu,y,hy,he⟩:=Submodule.mem_sup.mp hNz
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hy
  have hdiff:N z-c • z∈S:=by rw [←he]; simpa using hu
  by_cases hc:c=0
  · simpa [hc] using hdiff
  · have hterm:N (N z-c • z)+c • (N z-c • z)∈S:=
      S.add_mem (hS _ hdiff) (S.smul_mem _ hdiff)
    have heq:N (N z-c • z)+c • (N z-c • z)=-(c*c) • z:=by
      simp [map_sub,map_smul,hn,smul_sub,smul_smul] <;> module
    rw [heq] at hterm
    have hh:=S.smul_mem (-(c*c)⁻¹) hterm
    exfalso
    apply hz
    have hi:(-(c*c)⁻¹)*(-(c*c))=1:=by rw [neg_mul_neg,inv_mul_cancel₀ (mul_ne_zero hc hc)]
    rwa [smul_smul,hi,one_smul] at hh

theorem square_shift_flag (A B:Module.End K W) (b:K)
    (hf:HasFlag A B) (hn:∀x,(B-b • (1:Module.End K W)) ((B-b • (1:Module.End K W)) x)=0) :
    ∃n:ℕ,∃f:ℕ→Submodule K W,
      f 0=⊥∧f n=⊤∧(∀i<n,∀x∈f (i+1),A x∈f i)∧
        (∀i<n,∀x∈f (i+1),(B-b • (1:Module.End K W)) x∈f i) := by
  obtain ⟨n,F,h0,ht,hs,hB,hA⟩:=hf
  let N:=B-b • (1:Module.End K W)
  have hN(i:ℕ)(hi:i≤n)(x:W)(hx:x∈F i):N x∈F i := by
    change B x-b • x∈F i
    exact (F i).sub_mem (hB i hi x hx) ((F i).smul_mem _ hx)
  refine ⟨n,F,h0,ht,hA,?_⟩
  intro i hi x hx
  obtain ⟨z,hz,hF⟩:=hs i hi
  have hmem:z∈F (i+1):=by rw [hF]; exact Submodule.mem_sup.mpr ⟨0,Submodule.zero_mem _,z,Submodule.mem_span_singleton_self z,zero_add z⟩
  have hNz:N z∈F i := by
    apply square_nil_lowers_step N (F i) z hz (hN i (by omega)) hn
    rw [←hF]
    exact hN (i+1) (by omega) z hmem
  rw [hF] at hx
  obtain ⟨u,hu,y,hy,rfl⟩:=Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hy
  change N (u+c • z)∈F i
  rw [map_add,map_smul]
  exact (F i).add_mem (hN i (by omega) u hu) ((F i).smul_mem _ hNz)

/-- Nonzero scalar coefficient: walk the actual common flag rather
than build an inverse or a generic nilpotent matrix framework. -/
theorem nonzero_constant (A B:Module.End K W)(b δ s:K)
    (hδ:δ≠0)(hf:HasFlag A B)
    (hn:∀x,(B-b • (1:Module.End K W)) ((B-b • (1:Module.End K W)) x)=0)
    (C:Module.End K W)
    (h:∀x,C (A x+δ • x+s • (B-b • (1:Module.End K W)) x)=0):
    C=0 := by
  obtain ⟨n,F,h0,ht,ha,hh⟩:=square_shift_flag A B b hf hn
  have kill(i:ℕ)(hi:i≤n):∀x∈F i,C x=0:=by
    induction i with
    | zero =>
      intro x hx
      rw [h0,Submodule.mem_bot] at hx
      rw [hx,map_zero]
    | succ i ih =>
      intro x hx
      have hlt:i<n:=by omega
      have hAx:=ih (by omega) (A x) (ha i hlt x hx)
      have hNx:=ih (by omega) _ (hh i hlt x hx)
      have he:=h x
      simp only [map_add,map_smul,hAx,hNx,smul_zero,zero_add,add_zero] at he
      exact (smul_eq_zero.mp he).resolve_left hδ
  ext x
  exact kill n (by omega) x (by rw [ht]; exact Submodule.mem_top)

#print axioms square_nil_lowers_step
#print axioms nonzero_constant
end RankFiveQ1DoubleNonzero
