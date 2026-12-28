/- Actual faithful IMM realization of the unique dual extreme.
   The zero and nonzero diagonal branches are genuinely different. -/
import SplitThreeExtremeCatalog
set_option autoImplicit false
namespace P029.DualAcceptance
open scoped Pointwise
open P029.SplitRing P029.ExtremeCatalog P029.ActualIMM P029.GenericNecessity
variable {k:Type*}[Field k]
local instance : Module (R k) (DualTop k × k) := nativeAction dualMark

theorem dualAct (r:R k)(z:DualTop k×k):
    r • z=(r.fst • z.1,r.fst*z.2+z.1 r.snd):=generalAction dualMark r z

def h0 : H k := Pi.single 0 1
def x0 : DualTop k := LinearMap.proj 0

theorem x0h0 : (x0 (k:=k)) (h0 (k:=k))=1:=by simp [x0,h0]

theorem dual_radical_image (w:k):
    (TrivSqZeroExt.inr (h0 (k:=k)):R k) • ((w • x0,0):(DualTop k × k))=(0,w):=by
  rw [dualAct]
  change ((0:k) • (w • x0),(0:k)*0+(w • x0) h0)=(0,w)
  simp [x0h0,smul_eq_mul]

theorem underlying_dual_faithful : FaithfulSMul (R k) ((DualTop k × k)):=by
  constructor
  intro a b he
  have hfst:=congrArg Prod.snd (he ((0,1):(DualTop k × k)))
  rw [dualAct,dualAct] at hfst
  have h1:a.fst=b.fst:=by simpa using hfst
  have h2:a.snd=b.snd:=by
    funext i
    let x:DualTop k:=LinearMap.proj i
    have h:=congrArg Prod.snd (he ((x,0):(DualTop k × k)))
    rw [dualAct,dualAct] at h
    simpa [x] using h
  exact TrivSqZeroExt.ext h1 h2

theorem scalar_inl (c:k)(z:(DualTop k × k)):
    (TrivSqZeroExt.inl c:R k) • z=(c • z.1,c*z.2):=by
  rw [dualAct]
  change (c • z.1,c*z.2+z.1 0)=_
  simp

theorem map_zero_top (f:Module.End (R k) ((DualTop k × k)))(w:k):
    (f ((0,w):(DualTop k × k))).1=0:=by
  have h:=congrArg Prod.fst (f.map_smul (TrivSqZeroExt.inr (h0 (k:=k))) ((w • x0,0):(DualTop k × k)))
  rw [dual_radical_image,dualAct] at h
  change (f ((0,w):(DualTop k × k))).1=(0:k) • (f ((w • x0,0):(DualTop k × k))).1 at h
  simpa using h

theorem vertical_scalar (f:Module.End (R k) ((DualTop k × k)))(w:k):
    f ((0,w):(DualTop k × k))=(0,w*(f ((0,1):(DualTop k × k))).2):=by
  have h:=f.map_smul (TrivSqZeroExt.inl w) ((0,1):(DualTop k × k))
  rw [scalar_inl,scalar_inl,map_zero_top f 1] at h
  simpa using h

theorem dual_diagonal (f:Module.End (R k) ((DualTop k × k))):
    ∃ t:k,∀ z:(DualTop k × k),f z=(t • z.1,(f ((z.1,0):(DualTop k × k))).2+t*z.2):=by
  let t:=(f ((0,1):(DualTop k × k))).2
  have htop (x:DualTop k):(f ((x,0):(DualTop k × k))).1=t • x:=by
    apply LinearMap.ext
    intro h
    have he:=f.map_smul (TrivSqZeroExt.inr h) ((x,0):(DualTop k × k))
    rw [dualAct,dualAct] at he
    change f ((0 • x,0*0+x h):(DualTop k × k))=(0 • (f ((x,0):(DualTop k × k))).1,0*(f ((x,0):(DualTop k × k))).2+(f ((x,0):(DualTop k × k))).1 h) at he
    have he' : f ((0,x h):(DualTop k × k))=(0,(f ((x,0):(DualTop k × k))).1 h):=by simpa using he
    rw [vertical_scalar] at he'
    have hh:=congrArg Prod.snd he'
    change x h*t=(f ((x,0):(DualTop k × k))).1 h at hh
    simpa [t,smul_eq_mul,mul_comm] using hh.symm
  refine ⟨t,?_⟩
  intro z
  have hz:z=((z.1,0):(DualTop k × k))+(0,z.2):=by ext <;> simp
  nth_rw 1 [hz]
  rw [map_add,vertical_scalar]
  apply Prod.ext
  · change (f ((z.1,0):(DualTop k × k))).1+0=t • z.1
    rw [add_zero,htop]
  · change (f ((z.1,0):(DualTop k × k))).2+z.2*t=(f ((z.1,0):(DualTop k × k))).2+t*z.2
    rw [mul_comm z.2 t]

theorem underlying_dualIMM : IsIMM (R k) ((DualTop k × k)):=by
  classical
  intro f
  obtain ⟨t,hf⟩:=dual_diagonal f
  by_cases ht:t=0
  · let S:=LinearMap.range f
    let I:Ideal (R k):={
      carrier:={r|∀ z:(DualTop k × k),r • z∈S}
      zero_mem':=by
        intro z
        have hz : (0:R k) • z=(0:(DualTop k×k)) := zero_smul (R k) z
        exact hz.symm ▸ S.zero_mem

      add_mem':=by intro r s hr hs z; rw [add_smul]; exact S.add_mem (hr z) (hs z)
      smul_mem':=by intro r s hs z; change (r*s) • z∈S; rw [mul_smul]; exact S.smul_mem r (hs z)}
    refine ⟨I,le_antisymm ?_ ?_⟩
    · rintro m ⟨z,rfl⟩
      let w:=(f ((z.1,0):(DualTop k × k))).2
      have hz:f z=(0,w):=by
        calc
          f z=(t • z.1,(f ((z.1,0):(DualTop k×k))).2+t*z.2):=hf z
          _=(0,w):=by rw [ht]; simp only [zero_smul,zero_mul,add_zero,w]
      rw [hz]
      by_cases hw:w=0
      · rw [hw]; exact (I • (⊤:Submodule (R k) ((DualTop k × k)))).zero_mem
      have ha:(TrivSqZeroExt.inr (h0 (k:=k)):R k)∈I:=by
        intro v
        rw [dualAct]
        change ((0:k) • v.1,(0:k)*v.2+v.1 h0)∈LinearMap.range f
        have hscale:= f.map_smul (TrivSqZeroExt.inl (v.1 h0 / w)) z
        refine ⟨(TrivSqZeroExt.inl (v.1 h0 / w):R k) • z,?_⟩
        rw [hscale,hz,scalar_inl]
        simp [div_mul_cancel₀ _ hw]
      have hp:=Submodule.smul_mem_smul ha
        (Submodule.mem_top:((w • x0,0):(DualTop k × k))∈(⊤:Submodule (R k) ((DualTop k × k))))
      rw [dual_radical_image] at hp
      exact hp
    · apply Submodule.smul_le.mpr
      intro r hr z hz; exact hr z
  · have hs:Function.Surjective f:=by
      intro z
      let x:=t⁻¹ • z.1
      refine ⟨(x,t⁻¹*(z.2-(f ((x,0):(DualTop k × k))).2)),?_⟩
      rw [hf]
      apply Prod.ext
      · change t • (t⁻¹ • z.1)=z.1
        rw [smul_smul,mul_inv_cancel₀ ht,one_smul]
      · change (f ((x,0):(DualTop k × k))).2+t*(t⁻¹*(z.2-(f ((x,0):(DualTop k × k))).2))=z.2
        rw [← mul_assoc,mul_inv_cancel₀ ht,one_mul]
        ring
    exact ⟨⊤,by rw [Submodule.top_smul,LinearMap.range_eq_top.mpr hs]⟩

theorem dual_faithful : FaithfulSMul (R k) (DualRep k):=underlying_dual_faithful
theorem dualIMM : IsIMM (R k) (DualRep k):=underlying_dualIMM

#print axioms dual_faithful
#print axioms dual_diagonal
#print axioms dualIMM
end P029.DualAcceptance
