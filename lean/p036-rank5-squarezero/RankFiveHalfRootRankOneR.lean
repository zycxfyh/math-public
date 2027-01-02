import RankFiveHalfRootRankOnePencil
import RankFiveHalfRootDimTwo
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-! UNCOMPILED. All cases in the actual rank-one R branch of the half-root
pencil common annihilator. K is an arbitrary characteristic-zero field;
linear maps and their actual ranges/kernels, no matrix classification. -/
namespace RankFiveHalfRoot
open LinearMap Submodule
variable {K W : Type*} [Field K] [CharZero K]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem rank_le_three_fourth_zero (A : Module.End K W)
    (hd : Module.finrank K W≤4) (h4 : A^4=0) :
    imageRank A≤3 := by
  have hdim := A.finrank_range_add_finrank_ker
  change imageRank A+Module.finrank K (LinearMap.ker A)=Module.finrank K W at hdim
  have h₂ := rank_mul_lower A A
  have h₃ := rank_mul_lower A (A*A)
  have h₄ := rank_mul_lower A (A*(A*A))
  have hh : A*(A*(A*A))=0 := by simpa [pow_succ,mul_assoc] using h4
  rw [hh] at h₄
  have hz : imageRank (0 : Module.End K W)=0 := by simp [imageRank]
  rw [hz] at h₄
  omega

/-- Rank at most two and fourth-power zero imply third-power zero.
Proof uses only native rank-nullity twice, not Jordan classification. -/
theorem cube_zero_of_rank_le_two_fourth_zero (A : Module.End K W)
    (hr : imageRank A≤2) (h4 : A^4=0) : A^3=0 := by
  by_contra hne
  have hne' : A*(A*A)≠0 := by simpa [pow_succ,mul_assoc] using hne
  have hpos := rank_pos_of_ne_zero (A*(A*A)) hne'
  have hpow4 : A*(A*(A*A))=0 := by simpa [pow_succ,mul_assoc] using h4
  have h4' (v : W) : A (A (A (A v)))=0 :=
    congrArg (fun f : Module.End K W=>f v) hpow4
  have hle₁ : LinearMap.range (A*(A*A)) ≤
      LinearMap.range (A*A) ⊓ LinearMap.ker A := by
    rintro x ⟨v,rfl⟩
    exact ⟨⟨A v,rfl⟩,h4' v⟩
  have hle₂ : LinearMap.range (A*A)≤LinearMap.range A := by
    rintro x ⟨v,rfl⟩
    exact ⟨A v,rfl⟩
  have hle₃ : LinearMap.range (A*(A*A))≤
      LinearMap.range A ⊓ LinearMap.ker A := by
    rintro x ⟨v,rfl⟩
    exact ⟨⟨A (A v),rfl⟩,h4' v⟩
  have hm₁ := Submodule.finrank_mono hle₁
  have hm₂ := Submodule.finrank_mono hle₂
  have hm₃ := Submodule.finrank_mono hle₃
  have hsum₁ := rank_mul_add_inf A A
  have hsum₂ := rank_mul_add_inf A (A*A)
  change imageRank (A*(A*A))≤Module.finrank K
    (LinearMap.range (A*A) ⊓ LinearMap.ker A : Submodule K W) at hm₁
  change imageRank (A*A) ≤ imageRank A at hm₂
  change imageRank (A*(A*A))≤Module.finrank K
    (LinearMap.range A ⊓ LinearMap.ker A : Submodule K W) at hm₃
  omega

theorem scalar_on_line_killed (A : Module.End K W) (h4 : A^4=0)
    {v : W} (hv : v≠0) (h : A v∈Submodule.span K {v}) : A v=0 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  exact kills_of_smul A h4 hv hc.symm

theorem nonzero_eval_functional (φ : W→ₗ[K] K) (h : φ≠0) :
    ∃ x : W,φ x≠0 := by
  by_contra hn
  push_neg at hn
  apply h
  ext x
  exact hn x

theorem nonzero_functional_kernel_dim
    (φ : W→ₗ[K] K) (h : φ≠0) :
    Module.finrank K (LinearMap.ker φ)+1=Module.finrank K W := by
  obtain ⟨x,hx⟩ := nonzero_eval_functional φ h
  have hs : Function.Surjective φ := by
    intro a
    refine ⟨(a/φ x) • x,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]
  have hr : LinearMap.range φ=⊤ := LinearMap.range_eq_top.mpr hs
  have hd := φ.finrank_range_add_finrank_ker
  rw [hr] at hd
  simp only [finrank_top,Module.finrank_self] at hd
  omega

/-- If a nonzero rank-one R = v φ lies in the all-nilpotent pencil, these
are the actual scalar and vector consequences of the six used identities. -/
theorem common_kernel_R_rank_one (Z P R : Module.End K W)
    (hd : Module.finrank K W=4) (hRank : imageRank R=1)
    (hnil : ∀ t a b : K,(t • Z+a • P+b • R)^4=0)
    (h₀ : Z*Z*P+Z*R=0)
    (h₁ : (Z*P+P*Z)*P+(2:K) • (Z*Z*R)+P*R=0)
    (h₂ : (Z*R+R*Z)*P+R*R=0)
    (h₃ : P*P*P+(2:K) • ((Z*P+P*Z)*R)=0)
    (h₄ : (P*R+R*P)*P+(2:K) • ((Z*R+R*Z)*R)=0)
    :
    ∃ w : W,w≠0 ∧ Z w=0 ∧ P w=0 ∧ R w=0 := by
  classical
  obtain ⟨v,hv,φ,hφ⟩ := rank_one_factor R hRank
  have hR (x : W) : R x=φ x • v := by rw [hφ]; rfl
  have hφne : φ≠0 := by
    intro hh
    have hzero : R=0 := by ext x; simp [hR,hh]
    have hzr : imageRank (0 : Module.End K W)=0 := by simp [imageRank]
    rw [hzero,hzr] at hRank
    omega
  obtain ⟨u,hu⟩ := nonzero_eval_functional φ hφne
  have hZ4 : Z^4=0 := by simpa using hnil 1 0 0
  have hP4 : P^4=0 := by simpa using hnil 0 1 0
  have hzR (t : K) : (Z+t • R)^4=0 := by simpa using hnil 1 0 t
  have hzP (t : K) : (Z+t • P)^4=0 := by simpa using hnil 1 t 0
  obtain ⟨hφv,hφZv,_,_⟩ := rank_one_pencil_moments Z v hv φ hZ4
    (fun t=>by rw [←hφ]; exact hzR t)
  have hRR (x : W) : R (R x)=0 := by
    rw [hR x,map_smul,hR v,hφv,zero_smul,smul_zero]
  have hRZR (x : W) : R (Z (R x))=0 := by
    rw [hR x,map_smul,map_smul,hR (Z v),hφZv,zero_smul,smul_zero]
  have heZ (x : W) :
      φ (P x) • Z v + φ (Z (P x)) • v=0 := by
    have h := congrArg (fun f : Module.End K W=>f x) h₂
    change Z (R (P x))+R (Z (P x))+R (R x)=0 at h
    rw [hRR,add_zero,hR (P x),map_smul,hR (Z (P x))] at h
    exact h
  have heP (x : W) :
      φ (P x) • P v + φ (P (P x)) • v=0 := by
    have h := congrArg (fun f : Module.End K W=>f x) h₄
    change P (R (P x))+R (P (P x))+
      (2:K) • (Z (R (R x))+R (Z (R x)))=0 at h
    simp only [hRR,hRZR,map_zero,add_zero,zero_add,smul_zero] at h
    rw [hR (P x),map_smul,hR (P (P x))] at h
    exact h
  by_cases hex : ∃ x : W,φ (P x)≠0
  · obtain ⟨x,hx⟩ := hex
    have hf (z : W) (c : K)
        (hh : φ (P x) • z+c • v=0) : z∈Submodule.span K {v} := by
      have he : φ (P x) • z=-(c • v) := by
        calc
          _ = φ (P x) • z+c • v-c • v := by abel
          _ = _ := by rw [hh]; simp
      apply ((Submodule.span K {v}).smul_mem_iff hx).mp
      rw [he]
      exact (Submodule.span K {v}).neg_mem
        ((Submodule.span K {v}).smul_mem c (Submodule.mem_span_singleton_self v))
    exact ⟨v,hv,scalar_on_line_killed Z hZ4 hv (hf _ _ (heZ x)),
      scalar_on_line_killed P hP4 hv (hf _ _ (heP x)),by simp [hR,hφv]⟩
  push_neg at hex
  have hφP (x : W) : φ (P x)=0 := hex x
  have hφZP (x : W) : φ (Z (P x))=0 := by
    have h := heZ x
    simp only [hφP,zero_smul,zero_add] at h
    exact (smul_eq_zero.mp h).resolve_right hv
  have hZ2P (x : W) : Z (Z (P x))+φ x • Z v=0 := by
    have h := congrArg (fun f : Module.End K W=>f x) h₀
    change Z (Z (P x))+Z (R x)=0 at h
    simpa only [hR,map_smul] using h
  have hP3 (x : W) :
      P (P (P x))+(2:K) • (φ x • (Z (P v)+P (Z v)))=0 := by
    have h := congrArg (fun f : Module.End K W=>f x) h₃
    change P (P (P x))+(2:K) • (Z (P (R x))+P (Z (R x)))=0 at h
    simpa only [hR,map_smul,←smul_add] using h
  have hRel (x : W) :
      Z (P (P x))+P (Z (P x))+
        φ x • ((2:K) • Z (Z v)+P v)=0 := by
    have h := congrArg (fun f : Module.End K W=>f x) h₁
    change Z (P (P x))+P (Z (P x))+(2:K) • Z (Z (R x))+P (R x)=0 at h
    rw [hR x] at h
    simp only [map_smul,smul_smul] at h
    simp only [smul_add,smul_smul]
    rw [mul_comm (φ x) (2:K)]
    simpa only [add_assoc] using h
  by_cases hp0 : P=0
  · have h := hZ2P u
    simp only [hp0,LinearMap.zero_apply,map_zero,zero_add] at h
    exact ⟨v,hv,(smul_eq_zero.mp h).resolve_left hu,by simp [hp0],by simp [hR,hφv]⟩
  have hpPos := rank_pos_of_ne_zero P hp0
  have hpLe := rank_le_three_fourth_zero P (by omega) hP4
  have hφdim := nonzero_functional_kernel_dim φ hφne
  have hφ3 : Module.finrank K (LinearMap.ker φ)=3 := by omega
  have hPφ : LinearMap.range P≤LinearMap.ker φ := by
    rintro x ⟨y,rfl⟩
    exact hφP y
  -- Rank three: restrict to the actual three-dimensional kernel of φ.
  by_cases hp3 : imageRank P=3
  · let L := LinearMap.ker φ
    have hEq : LinearMap.range P=L :=
      Submodule.eq_of_le_of_finrank_le hPφ (by change Module.finrank K (LinearMap.ker φ) ≤ imageRank P; omega)
    have hpS : ∀ x∈L,P x∈L := fun x _=>hφP x
    have hzS : ∀ x∈L,Z x∈L := by
      intro x hx
      rw [←hEq] at hx
      obtain ⟨y,rfl⟩ := hx
      exact hφZP y
    let A : Module.End K L := LinearMap.codRestrict L (P.comp L.subtype)
      (fun x=>hpS x x.property)
    let B : Module.End K L := LinearMap.codRestrict L (Z.comp L.subtype)
      (fun x=>hzS x x.property)
    have hA3 : A^3=0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change P (P (P x.val))=0
      have h := hP3 x.val
      simpa [show φ x.val=0 from x.property] using h
    have hB4 : B^4=0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (Z^4) x.val=0
      exact congrArg (fun f : Module.End K W=>f x.val) hZ4
    have hRel' : B*A*A + A*B*A=0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change Z (P (P x.val))+P (Z (P x.val))=0
      simpa [show φ x.val=0 from x.property] using hRel x.val
    have hPencil (t : K) : (B+t • A)^4=0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change ((Z+t • P)^4) x.val=0
      exact congrArg (fun f : Module.End K W=>f x.val) (hzP t)
    obtain ⟨w,hw,hwz,hwp⟩ := common_kernel_R_zero_of_pencil B A
      (by change 0<Module.finrank K (LinearMap.ker φ); omega)
      (by change Module.finrank K (LinearMap.ker φ)≤4; omega)
      hB4 hA3 hRel' hPencil
    refine ⟨w,fun h=>hw (Subtype.ext h),congrArg Subtype.val hwz,congrArg Subtype.val hwp,?_⟩
    simp [hR,show φ w.val=0 from w.property]
  -- Rank two: split P²≠0 and P²=0.
  by_cases hp2 : imageRank P=2
  · have hpCube : P^3=0 := cube_zero_of_rank_le_two_fourth_zero P (by omega) hP4
    have hpCube' (x : W) : P (P (P x))=0 := by
      have hh := congrArg (fun f : Module.End K W=>f x) hpCube
      simpa [pow_succ,mul_apply_eq_comp] using hh
    by_cases hpSq : P*P=0
    · have hpSq' (x : W) : P (P x)=0 :=
        congrArg (fun f : Module.End K W=>f x) hpSq
      have hrk : LinearMap.range P≤LinearMap.ker P := by
        rintro x ⟨y,rfl⟩
        exact hpSq' y
      have hdim := P.finrank_range_add_finrank_ker
      change imageRank P+Module.finrank K (LinearMap.ker P)=Module.finrank K W at hdim
      have heq : LinearMap.range P=LinearMap.ker P :=
        Submodule.eq_of_le_of_finrank_le hrk (by change Module.finrank K (LinearMap.ker P) ≤ imageRank P; omega)
      have hsum : Z (P v)+P (Z v)=0 := by
        have hh := hP3 u
        rw [hpCube' u,zero_add] at hh
        exact (smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by norm_num))).resolve_left hu
      have hneg : Z (P v)=-(P (Z v)) := by
        calc
          _ = Z (P v)+P (Z v)-P (Z v) := by abel
          _ = _ := by rw [hsum]; simp
      by_cases hPv : P v=0
      · have hvk : v∈LinearMap.ker P := hPv
        rw [←heq] at hvk
        obtain ⟨y,hy⟩ := hvk
        have hZv : P (Z v)=0 := by simpa [hPv] using hsum
        by_cases hzv : Z v=0
        · exact ⟨v,hv,hzv,hPv,by simp [hR,hφv]⟩
        · have hz2 := hZ2P y
          rw [hy] at hz2
          have hzEq : Z (Z v)=(-φ y) • Z v := by
            rw [neg_smul]
            calc
              _ = Z (Z v)+φ y • Z v-φ y • Z v := by abel
              _ = _ := by rw [hz2]; simp
          exact ⟨Z v,hzv,kills_of_smul Z hZ4 hzv hzEq,hZv,by simp [hR,hφZv]⟩
      · -- The image of ker φ under P is exactly a line.
        let L := LinearMap.ker φ
        let f : L→ₗ[K] W := P.comp L.subtype
        have hkerPφ : LinearMap.ker P≤L := by rw [←heq]; exact hPφ
        have hfker : LinearMap.ker f=(LinearMap.ker P).comap L.subtype := rfl
        have hfK : Module.finrank K (LinearMap.ker f)=Module.finrank K (LinearMap.ker P) := by
          rw [hfker]
          exact (Submodule.comapSubtypeEquivOfLe hkerPφ).finrank_eq
        have hfN := f.finrank_range_add_finrank_ker
        have hf1 : Module.finrank K (LinearMap.range f)=1 := by
          change Module.finrank K (LinearMap.range f)+Module.finrank K (LinearMap.ker f)=Module.finrank K L at hfN
          change Module.finrank K L=3 at hφ3
          rw [hfK] at hfN
          omega
        have hpv : P v∈LinearMap.range f := ⟨⟨v,hφv⟩,rfl⟩
        have hpzv : P (Z v)∈LinearMap.range f := ⟨⟨Z v,hφZv⟩,rfl⟩
        have hline := eq_span_singleton_of_mem_of_finrank_eq_one hf1 hpv hPv
        have hzp : Z (P v)∈Submodule.span K {P v} := by
          rw [←hline,hneg]
          exact (LinearMap.range f).neg_mem hpzv
        exact ⟨P v,hPv,scalar_on_line_killed Z hZ4 hPv hzp,hpSq' v,by simp [hR,hφP]⟩
    · have hxpos : 0<Module.finrank K (LinearMap.range (P*P)) := rank_pos_of_ne_zero (P*P) hpSq
      obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hxpos
      -- x is a nonzero vector in range(P²).
      obtain ⟨y,hy⟩ := x.property
      have hy' : P (P y)≠0 := by
        intro hh
        apply hx
        apply Subtype.ext
        exact hy.symm.trans hh
      have hpy : P (P (P y))=0 := hpCube' y
      have hpzy : P (Z (P (P y)))=0 := by
        have hh := hRel (P y)
        simpa [hφP,hpCube' y] using hh
      have hzzy : Z (Z (P (P y)))=0 := by
        have hh := hZ2P (P y)
        simpa [hφP] using hh
      by_cases hz : Z (P (P y))=0
      · exact ⟨P (P y),hy',hz,hpy,by simp [hR,hφP]⟩
      · exact ⟨Z (P (P y)),hz,hzzy,hpzy,by simp [hR,hφZP]⟩
  -- Rank one P: use actual factorisation P=p ψ and rank-one pencil moments.
  have hp1 : imageRank P=1 := by omega
  obtain ⟨p,hp,ψ,hψ⟩ := rank_one_factor P hp1
  have hP (x : W) : P x=ψ x • p := by rw [hψ]; rfl
  have hψne : ψ≠0 := by
    intro hh
    apply hp0
    ext x; simp [hP,hh]
  obtain ⟨a,ha⟩ := nonzero_eval_functional ψ hψne
  obtain ⟨hψp,hψZp,hψZ2p,hψZ3p⟩ := rank_one_pencil_moments Z p hp ψ hZ4
    (fun t=>by rw [←hψ]; exact hzP t)
  have hφp : φ p=0 := by
    have hh := hφP a
    rw [hP,map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left ha
  have hφZp : φ (Z p)=0 := by
    have hh := hφZP a
    rw [hP,map_smul,map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left ha
  have hZp (x : W) : ψ x • Z (Z p)+φ x • Z v=0 := by
    have hh := hZ2P x
    simpa only [hP,map_smul] using hh
  by_cases hex : ∃ x : W,ψ x=0 ∧ φ x≠0
  · obtain ⟨x,hx,hxn⟩ := hex
    have hh := hZp x
    simp only [hx,zero_smul,zero_add] at hh
    have hzv := (smul_eq_zero.mp hh).resolve_left hxn
    have hh' := hZp a
    simp only [hzv,smul_zero,add_zero] at hh'
    have hz2p := (smul_eq_zero.mp hh').resolve_left ha
    by_cases hz : Z p=0
    · exact ⟨p,hp,hz,by simp [hP,hψp],by simp [hR,hφp]⟩
    · exact ⟨Z p,hz,hz2p,by simp [hP,hψZp],by simp [hR,hφZp]⟩
  · push_neg at hex
    have hz4p : Z (Z (Z (Z p)))=0 := by
      have hh := congrArg (fun f : Module.End K W=>f p) hZ4
      simpa [pow_succ,mul_apply_eq_comp] using hh
    by_cases hz3 : Z (Z (Z p))=0
    · by_cases hz2 : Z (Z p)=0
      · by_cases hz1 : Z p=0
        · exact ⟨p,hp,hz1,by simp [hP,hψp],by simp [hR,hex p hψp]⟩
        · exact ⟨Z p,hz1,hz2,by simp [hP,hψZp],by simp [hR,hex _ hψZp]⟩
      · exact ⟨Z (Z p),hz2,hz3,by simp [hP,hψZ2p],by simp [hR,hex _ hψZ2p]⟩
    · exact ⟨Z (Z (Z p)),hz3,hz4p,by simp [hP,hψZ3p],by simp [hR,hex _ hψZ3p]⟩

-- #print axioms rank_le_three_fourth_zero
-- #print axioms cube_zero_of_rank_le_two_fourth_zero
-- #print axioms nonzero_functional_kernel_dim
-- #print axioms common_kernel_R_rank_one
end RankFiveHalfRoot
