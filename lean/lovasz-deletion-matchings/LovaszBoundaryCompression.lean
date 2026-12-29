import LovaszBoundaryPairing
import LovaszSharedPairPath

namespace LovaszMin.BoundaryComponents
open Classical BasisCatalog
noncomputable section
variable {n k : Nat} (e : Fin k ↪ Fin n) (p q : Fin n→Fin n)
    (hp : Function.Involutive p) (hq : Function.Involutive q) (r : Fin n)
    (hpf : ∀ v,p v=v ↔ v∈Set.range e)
    (hqf : ∀ v,q v=v ↔ v=r)
local notation "F" => endpointMate p q hp hq
local notation "H" => unionGraph p q hp hq
include hp hq hpf hqf

/-- The deleted root is either on the distinguished path itself, or its
unique boundary component hits the path at the omitted index. -/
theorem omitted_index :
    ∃ s : Fin k, (e s=r) ∨ (r∉Set.range e ∧ F r=e s) := by
  by_cases hr:r∈Set.range e
  · obtain ⟨s,hs⟩:=hr
    exact ⟨s,Or.inl hs⟩
  · have hact : Active p q r := ⟨Or.inr ((hqf r).mpr rfl),fun h=>hr ((hpf r).mp h.1)⟩
    obtain ⟨hne,hb,_⟩ := endpointMate_spec p q hp hq r hact
    have hh : F r∈Set.range e := by
      rcases hb with hf|hf
      · exact (hpf _).mp hf
      · exact False.elim (hne ((hqf _).mp hf))
    obtain ⟨s,hs⟩ := hh
    exact ⟨s,Or.inr ⟨hr,hs.symm⟩⟩

structure CompressedBoundary (e : Fin k ↪ Fin n) (p q : Fin n→Fin n)
    (hp : Function.Involutive p) (hq : Function.Involutive q) (r : Fin n) where
  s : Fin k
  mate : Fin k→Fin k
  fixed : mate s=s
  retained : ∀ x≠s,mate x≠s
  involutive : Function.Involutive mate
  noFixed : ∀ x≠s,mate x≠x
  real_endpoint : ∀ x≠s,e (mate x)=endpointMate p q hp hq (e x)
  root : e s=r ∨ (r∉Set.range e ∧ endpointMate p q hp hq r=e s)

/-- Exact boundary-pairing compression on any finite embedded path,
with a genuine component realization for each nondeleted index.
Parity and non-interlacing remain separate geometric theorems. -/
theorem compress_boundaries : Nonempty (CompressedBoundary e p q hp hq r) := by
  obtain ⟨s,hs⟩:=omitted_index e p q hp hq r hpf hqf
  have hpfix (x:Fin k) : p (e x)=e x := (hpf _).mpr ⟨x,rfl⟩
  have hrne (x : Fin k) (hx:x≠s) : e x≠r := by
    intro he
    rcases hs with hs|⟨hn,_⟩
    · exact hx (e.injective (he.trans hs.symm))
    · exact hn ⟨x,he⟩
  have hact (x : Fin k) (hx:x≠s) : Active p q (e x) := by
    exact ⟨Or.inl (hpfix x),fun he=>hrne x hx ((hqf _).mp he.2)⟩
  have hnr (x:Fin k) (hx:x≠s) : F (e x)≠r := by
    intro he
    rcases hs with hs|⟨hn,hs⟩
    · have hh:=endpointMate_active p q hp hq (e x) (hact x hx)
      rw [he,←hs] at hh
      exact hh.2 ⟨hpfix s,(hqf _).mpr hs⟩
    · have hi:=endpointMate_involutive p q hp hq (e x)
      rw [he,hs] at hi
      exact hx (e.injective hi.symm)
  have hex (x:Fin k) (hx:x≠s) : ∃ y:Fin k,e y=F (e x) := by
    have hb := (endpointMate_spec p q hp hq (e x) (hact x hx)).2.1
    rcases hb with hn|hn
    · exact (hpf _).mp hn
    · exact False.elim (hnr x hx ((hqf _).mp hn))
  let t (x:Fin k) := if hx:x≠s then Classical.choose (hex x hx) else s
  have hreal (x:Fin k) (hx:x≠s) : e (t x)=F (e x) := by
    simp only [t,dif_pos hx]
    exact Classical.choose_spec (hex x hx)
  have hret (x:Fin k) (hx:x≠s) : t x≠s := by
    intro he
    have hh := hreal x hx
    rw [he] at hh
    rcases hs with hs|⟨hn,hs⟩
    · exact hnr x hx (hh.symm.trans hs)
    · have h1 : F r=F (e x) := hs.trans hh
      have he' := (endpointMate_involutive p q hp hq).injective h1
      exact hrne x hx he'.symm
  have hnfix (x:Fin k) (hx:x≠s) : t x≠x := by
    intro he
    have hh:=hreal x hx
    rw [he] at hh
    exact (endpointMate_spec p q hp hq (e x) (hact x hx)).1 hh.symm
  have hfix : t s=s := by simp [t]
  have hinv : Function.Involutive t := by
    intro x
    by_cases hx:x=s
    · subst x; rw [hfix,hfix]
    · have he:=hreal (t x) (hret x hx)
      rw [hreal x hx,endpointMate_involutive p q hp hq] at he
      exact e.injective he
  exact ⟨⟨s,t,hfix,hret,hinv,hnfix,hreal,hs⟩⟩

/-- The actual shared complement involution: it fixes exactly path
vertices, and otherwise uses the common original matching. -/
def complementMate {m : Nat} {roots : I→Fin n} {ms : I→Fin n→Fin n}
    (P : SharedPairPath roots ms m) (v : Fin n) : Fin n :=
  if v∈Set.range P.e then v else ms 1 v

omit hp hq hpf hqf in
theorem complementMate_spec {m : Nat} {g : Graph n} {roots : I→Fin n} {ms : I→Fin n→Fin n}
    (P : SharedPairPath roots ms m) (hm : ∀ i,Matching g (some (roots i)) (ms i)) :
    Function.Involutive (complementMate P) ∧
      (∀ v,complementMate P v=v ↔ v∈Set.range P.e) := by
  refine ⟨?_,?_⟩
  · intro v
    by_cases hv:v∈Set.range P.e
    · simp [complementMate,hv]
    · obtain ⟨_,hne,hinv,hout⟩ := shared_outside_pair P hm hv
      simp [complementMate,hv,hout,hinv]
  · intro v
    by_cases hv:v∈Set.range P.e
    · simp [complementMate,hv]
    · obtain ⟨_,hne,_,_⟩ := shared_outside_pair P hm hv
      simp [complementMate,hv,hne]

/- Actual native finite graph and root matching instantiate the
compressed involution, without any assumption on shared pair count. -/
omit hp hq hpf hqf in
theorem original_compressed_boundary {m : Nat} {g : Graph n} {roots : I→Fin n} {ms : I→Fin n→Fin n}
    (P : SharedPairPath roots ms m) (hm : ∀ i,Matching g (some (roots i)) (ms i))
    (r : Fin n) (M : Fin n→Fin n) (hM:Matching g (some r) M) :
    Nonempty (CompressedBoundary P.e (complementMate P) M
      (complementMate_spec P hm).1 (mate_involution hM) r) :=
  compress_boundaries P.e _ M (complementMate_spec P hm).1 (mate_involution hM) r
    (complementMate_spec P hm).2 (mate_fixed_iff hM)

#print axioms omitted_index
#print axioms compress_boundaries
#print axioms complementMate_spec
#print axioms original_compressed_boundary

end
end LovaszMin.BoundaryComponents
