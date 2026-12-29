import RankFiveRankOneStable
import RankFiveFullFlag
import Mathlib.LinearAlgebra.Quotient.Basic

namespace RankFiveFamilyFlag
open RankFiveRankOneStable RankFiveRankOneCore RankFiveSuttlesBridge
open RankFiveInvariantTransfer RankFiveFullFlag
universe u v w
variable {K:Type u} [Field K] {U:Type v} [AddCommGroup U] [Module K U]
variable {W:Type w} [AddCommGroup W] [Module K W]

def HasFamilyFlag (A:U →ₗ[K] Module.End K W) (B:Module.End K W) : Prop :=
  ∃n:ℕ,∃ flag:ℕ→Submodule K W,
    flag 0=⊥ ∧ flag n=⊤ ∧
    (∀i<n,∃z:W,z∉flag i ∧ flag (i+1)=flag i ⊔ Submodule.span K {z}) ∧
    (∀i≤n,∀z∈flag i,B z∈flag i) ∧
    (∀u,∀i<n,∀z∈flag (i+1),A u z∈flag i)

def qFamily (A:U →ₗ[K] Module.End K W) (S:Submodule K W)
    (hs:∀u,∀x∈S,A u x∈S) : U →ₗ[K] Module.End K (W ⧸ S) where
  toFun u:=qEnd (A u) S (hs u)
  map_add' u v := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩:=S.mkQ_surjective x
    change S.mkQ (A (u+v) z)=S.mkQ (A u z)+S.mkQ (A v z)
    simp [map_add,LinearMap.add_apply]
  map_smul' c u := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩:=S.mkQ_surjective x
    change S.mkQ (A (c • u) z)=c • S.mkQ (A u z)
    simp [map_smul,LinearMap.smul_apply]

theorem qFamily_apply (A:U →ₗ[K] Module.End K W) (S:Submodule K W)
    (hs:∀u,∀x∈S,A u x∈S) (u:U) (z:W) :
    qFamily A S hs u (S.mkQ z)=S.mkQ (A u z) := qEnd_mk (A u) S (hs u) z

theorem qFamily_nil (A:U →ₗ[K] Module.End K W) (S:Submodule K W)
    (hs:∀u,∀x∈S,A u x∈S) (hn:∀u,A u ^4=0) :
    ∀u,qFamily A S hs u ^4=0 := by
  intro u
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩:=S.mkQ_surjective x
  simp only [pow_succ,pow_zero,Module.End.mul_apply,Module.End.one_apply,qFamily_apply,LinearMap.zero_apply]
  have hh:=congrArg (fun T:Module.End K W=>T z) (hn u)
  simp only [pow_succ,pow_zero,Module.End.mul_apply,Module.End.one_apply,LinearMap.zero_apply] at hh
  rw [hh,map_zero]

theorem qFamily_tensor (A:U →ₗ[K] Module.End K W) (S:Submodule K W)
    (hs:∀u,∀x∈S,A u x∈S) (hk:∀u,∀x∈S,A u x=0)
    (ht:∀u,∃φ:W →ₗ[K] K,∃z:W,A u=rankOne φ z) :
    ∀u,∃φ:(W ⧸ S) →ₗ[K] K,∃z:W ⧸ S,qFamily A S hs u=rankOne φ z := by
  intro u
  obtain ⟨φ,z,he⟩:=ht u
  by_cases hz:z=0
  · refine ⟨0,0,?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩:=S.mkQ_surjective x
    rw [qFamily_apply]
    simp [he,hz,rankOne]
  · have hφ:S≤LinearMap.ker φ := by
      intro x hx
      have hh:=hk u x hx
      rw [he] at hh
      exact (smul_eq_zero.mp (show φ x • z=0 from hh)).resolve_right hz
    refine ⟨S.liftQ φ hφ,S.mkQ z,?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩:=S.mkQ_surjective x
    change S.mkQ (A u w)=φ w • S.mkQ z
    simp [he,rankOne]

theorem qFamily_delta (E:Module.End K U) (a:U) (A:U →ₗ[K] Module.End K W)
    (B:Module.End K W) (S:Submodule K W)
    (hs:∀u,∀x∈S,A u x∈S) (hb:∀x∈S,B x∈S)
    (q2 q1 q0:K) (h:∀u,deltaOp E a B A q2 q1 q0 u=0) :
    ∀u,deltaOp E a (qEnd B S hb) (qFamily A S hs) q2 q1 q0 u=0 := by
  intro u
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩:=S.mkQ_surjective x
  have hh:=delta_intertwine E a B A (qEnd B S hb) (qFamily A S hs)
    S.mkQ (fun w=>(qEnd_mk B S hb w).symm)
    (fun v w=>(qFamily_apply A S hs v w).symm) q2 q1 q0 u z
  rw [h u,LinearMap.zero_apply,map_zero] at hh
  simpa using hh.symm

theorem lift_family_flag (A:U →ₗ[K] Module.End K W) (B:Module.End K W)
    (w:W) (hw:w≠0) (lam:K) (ha:∀u,A u w=0) (hb:B w=lam • w)
    (h:let S:=Submodule.span K {w}
       let hs:=fun u=>(span_eigenline_stable (A u) B w lam (ha u) hb).1
       let hB:∀x∈S,B x∈S := by
         intro x hx
         obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx
         rw [map_smul,hb,smul_smul]
         exact Submodule.mem_span_singleton.mpr ⟨c*lam,rfl⟩
       HasFamilyFlag (qFamily A S hs) (qEnd B S hB)) :
    HasFamilyFlag A B := by
  let S:=Submodule.span K {w}
  let hs:=fun u=>(span_eigenline_stable (A u) B w lam (ha u) hb).1
  have hB:∀x∈S,B x∈S := by
    intro x hx
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx
    rw [map_smul,hb,smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c*lam,rfl⟩
  change HasFamilyFlag (qFamily A S hs) (qEnd B S hB) at h
  obtain ⟨n,Fq,hzero,htop,hstep,hstable,hlower⟩:=h
  let F:ℕ→Submodule K W
    | 0=>⊥
    | i+1=>(Fq i).comap S.mkQ
  have hfirst:F 1=S := by
    change (Fq 0).comap S.mkQ=S
    rw [hzero,Submodule.comap_bot,Submodule.ker_mkQ]
  refine ⟨n+1,F,rfl,?_,?_,?_,?_⟩
  · change (Fq n).comap S.mkQ=⊤
    rw [htop,Submodule.comap_top]
  · intro i hi
    cases i with
    | zero =>
      refine ⟨w,?_,?_⟩
      · simpa [F] using hw
      · rw [hfirst]; change S=⊥⊔Submodule.span K {w}; simp [S]
    | succ i =>
      have hi':i<n:=by omega
      obtain ⟨u,hu,heq⟩:=hstep i hi'
      obtain ⟨z,hz⟩:=S.mkQ_surjective u
      refine ⟨z,?_,?_⟩
      · intro hz'
        apply hu
        change S.mkQ z∈Fq i at hz'
        simpa [hz] using hz'
      · change (Fq (i+1)).comap S.mkQ=(Fq i).comap S.mkQ⊔Submodule.span K {z}
        rw [heq,←hz]
        exact comap_span_step S.mkQ (Fq i) z
  · intro i hi x hx
    cases i with
    | zero =>
      have hx0:x=0:=by simpa [F] using hx
      simpa [F,hx0]
    | succ i =>
      have hi':i≤n:=by omega
      change S.mkQ x∈Fq i at hx
      change S.mkQ (B x)∈Fq i
      rw [qEnd_mk B S hB]
      exact hstable i hi' (S.mkQ x) hx
  · intro u i hi x hx
    cases i with
    | zero =>
      rw [hfirst] at hx
      have hx0:A u x=0:=span_eigenline_killed (A u) w (ha u) x hx
      simpa [F,hx0]
    | succ i =>
      have hi':i<n:=by omega
      change S.mkQ x∈Fq (i+1) at hx
      change S.mkQ (A u x)∈Fq i
      rw [←qFamily_apply A S hs]
      exact hlower u i hi' (S.mkQ x) hx

variable [IsAlgClosed K]
theorem rank_one_flag_aux (E:Module.End K U) (a:U) (q2 q1 q0:K)
    (hTwo:(2:K)≠0) (n:ℕ) :
    ∀ (V:Type w) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V=n →
    ∀(A:U →ₗ[K] Module.End K V) (B:Module.End K V),
      (∀u,A u ^4=0) → (∀u,deltaOp E a B A q2 q1 q0 u=0) →
      (∀u,∃φ:V →ₗ[K] K,∃z:V,A u=rankOne φ z) → HasFamilyFlag A B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hd A B hn hdelta ht
    by_cases hz:n=0
    · letI:Subsingleton V:=Module.finrank_zero_iff.mp (hd.trans hz)
      refine ⟨0,(fun _=>⊥),rfl,Subsingleton.elim _ _,?_,?_,?_⟩
      · intro i hi; omega
      · intro i hi x hx
        have h0:x=0:=Subsingleton.elim _ _
        simp [h0]
      · intro u i hi; omega
    · letI:Nontrivial V:=Module.nontrivial_of_finrank_pos (hd.symm ▸ Nat.pos_of_ne_zero hz)
      obtain ⟨w,hw,ha,lam,hb⟩:=common_eigenline E a B A q2 q1 q0 hTwo hn hdelta ht
      let S:=Submodule.span K {w}
      let hs:=fun u=>(span_eigenline_stable (A u) B w lam (ha u) hb).1
      have hB:∀x∈S,B x∈S := by
        intro x hx
        obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx
        rw [map_smul,hb,smul_smul]
        exact Submodule.mem_span_singleton.mpr ⟨c*lam,rfl⟩
      have hk:∀u,∀x∈S,A u x=0:=fun u=>span_eigenline_killed (A u) w (ha u)
      have hs0:S≠⊥ := by
        intro he
        apply hw
        have hm:w∈S:=Submodule.mem_span_singleton_self w
        simpa [he] using hm
      have hSpos:0<Module.finrank K S:=Nat.pos_of_ne_zero (fun e=>hs0 (Submodule.finrank_eq_zero.mp e))
      have hlt:Module.finrank K (V ⧸ S)<n := by
        have hh:=S.finrank_quotient_add_finrank
        omega
      have hq:=ih (Module.finrank K (V ⧸ S)) hlt (V ⧸ S) rfl
        (qFamily A S hs) (qEnd B S hB) (qFamily_nil A S hs hn)
        (qFamily_delta E a A B S hs hB q2 q1 q0 hdelta) (qFamily_tensor A S hs hk ht)
      exact lift_family_flag A B w hw lam ha hb hq

theorem rank_one_family_flag [FiniteDimensional K W] (E:Module.End K U) (a:U)
    (B:Module.End K W) (A:U →ₗ[K] Module.End K W) (q2 q1 q0:K)
    (hTwo:(2:K)≠0) (hn:∀u,A u ^4=0)
    (h:∀u,deltaOp E a B A q2 q1 q0 u=0)
    (ht:∀u,∃φ:W →ₗ[K] K,∃z:W,A u=rankOne φ z) :
    HasFamilyFlag A B := rank_one_flag_aux E a q2 q1 q0 hTwo _ W rfl A B hn h ht

#print axioms qFamily_tensor
#print axioms qFamily_delta
#print axioms lift_family_flag
#print axioms rank_one_family_flag
end RankFiveFamilyFlag
