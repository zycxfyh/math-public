/- STATIC, uncompiled. Actual short-closing windows of four different
   vertices. Consume GraphExterior only; no new graph framework. -/
import FCSullivanGraphExterior
namespace FCSullivanGraph
open FCSullivanLocal
variable {V : Type*}

def retreat {L : Nat} (i k : Fin L) : Fin L :=
  ⟨if k.val ≤ i.val then i.val-k.val else L+i.val-k.val, by
    have hi := i.isLt
    have hk := k.isLt
    split_ifs <;> omega⟩

theorem forward_distance_retreat {L : Nat} (i k : Fin L) :
    forwardDistance (retreat i k) i = k.val := by
  have hi := i.isLt
  have hk := k.isLt
  simp only [forwardDistance,retreat]
  split_ifs <;> omega

theorem forward_distance_advance {L : Nat} (i : Fin L) {k : Nat} (hk : k < L) :
    forwardDistance i (advance i k) = k := by
  have hi := i.isLt
  simp only [forwardDistance,advance]
  split_ifs <;> omega

def backWindow {L : Nat} (hL : 4 ≤ L) (i : Fin L) : Finset (Fin L) :=
  Finset.univ.image (fun k : Fin 4 => retreat i ⟨k.val, by have hk := k.isLt; omega⟩)

def forwardWindow {L : Nat} (i : Fin L) : Finset (Fin L) :=
  Finset.univ.image (fun k : Fin 4 => advance i k.val)

theorem back_window_card {L : Nat} (hL : 4 ≤ L) (i : Fin L) :
    (backWindow hL i).card = 4 := by
  unfold backWindow
  rw [Finset.card_image_of_injective,Finset.card_fin]
  intro a b he
  apply Fin.ext
  have hh := congrArg (fun k => forwardDistance k i) he
  change forwardDistance (retreat i ⟨a.val,_⟩) i =
    forwardDistance (retreat i ⟨b.val,_⟩) i at hh
  simpa only [forward_distance_retreat] using hh

theorem forward_window_card {L : Nat} (hL : 4 ≤ L) (i : Fin L) :
    (forwardWindow i).card = 4 := by
  unfold forwardWindow
  rw [Finset.card_image_of_injective,Finset.card_fin]
  intro a b he
  apply Fin.ext
  have ha : a.val < L := by have ha := a.isLt; omega
  have hb : b.val < L := by have hb := b.isLt; omega
  have hh := congrArg (forwardDistance i) he
  change forwardDistance i (advance i a.val) = forwardDistance i (advance i b.val) at hh
  simpa only [forward_distance_advance i ha, forward_distance_advance i hb] using hh

theorem back_window_distance {L : Nat} {hL : 4 ≤ L} (i j : Fin L)
    (hj : j ∈ backWindow hL i) : forwardDistance j i ≤ 3 := by
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hj
  have he : forwardDistance j i = k.val := by
    rw [← hk]
    exact forward_distance_retreat i ⟨k.val,by have hk := k.isLt; omega⟩
  have hlt := k.isLt
  omega

theorem forward_window_distance {L : Nat} (hL : 4 ≤ L) (i j : Fin L)
    (hj : j ∈ forwardWindow i) : forwardDistance i j ≤ 3 := by
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hj
  have hlt := k.isLt
  have he : forwardDistance i j = k.val := by
    rw [← hk]
    exact forward_distance_advance i (by omega)
  omega

/-- A mixed vertex cannot point back to a pure sending vertex.
    The latter has at most three actual missing cycle indices, while
    four genuine potential return paths each close a walk of length <=6. -/
theorem actual_no_mixed_to_sending [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x a : V) (hxa : x ≠ a) (hx : ∀ i, x ≠ c i) (ha : ∀ i, a ≠ c i)
    (hxo : (outOnCycle G c x).Nonempty) (hxi : (inOnCycle G c x).Nonempty)
    (haPure : ∀ i, ¬ G.Adj (c i) a) :
    ¬ G.Adj x a := by
  classical
  obtain ⟨i,hi⟩ := hxi
  have hix : G.Adj (c i) x := (Finset.mem_filter.mp hi).2
  have hN := other_missing_le_three hm hL h c hinj hc hcap x a hxa hx ha hxo ⟨i,hi⟩
  have h4 : 4 ≤ L := by omega
  apply impossible_mixed_cross G.Adj x a (backWindow h4 i) (missingOnCycle G c a)
    (by rw [back_window_card]) hN
  intro j hj hnot he
  have haj : G.Adj a (c j) := by
    by_contra hn
    exact hnot ((mem_missingOnCycle G c a j).2 ⟨hn,haPure j⟩)
  have hw := walk_snoc (walk_cons he (walk_cons haj (cycle_segment c hc j i))) hix
  have hmin := h.2 (forwardDistance j i+1+1+1) (by omega) ⟨x,hw⟩
  have hshort := back_window_distance i j hj
  omega

/-- Dually, a pure receiving vertex cannot point back to the mixed
    vertex, using four genuine paths in the positive cyclic direction. -/
theorem actual_no_receiving_to_mixed [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x b : V) (hxb : x ≠ b) (hx : ∀ i, x ≠ c i) (hb : ∀ i, b ≠ c i)
    (hxo : (outOnCycle G c x).Nonempty) (hxi : (inOnCycle G c x).Nonempty)
    (hbPure : ∀ i, ¬ G.Adj b (c i)) :
    ¬ G.Adj b x := by
  classical
  obtain ⟨i,hi⟩ := hxo
  have hxi' : G.Adj x (c i) := (Finset.mem_filter.mp hi).2
  have hN := other_missing_le_three hm hL h c hinj hc hcap x b hxb hx hb ⟨i,hi⟩ hxi
  have h4 : 4 ≤ L := by omega
  apply impossible_mixed_cross G.Adj b x (forwardWindow i) (missingOnCycle G c b)
    (by rw [forward_window_card h4]) hN
  intro j hj hnot he
  have hjb : G.Adj (c j) b := by
    by_contra hn
    exact hnot ((mem_missingOnCycle G c b j).2 ⟨hbPure j,hn⟩)
  have hw := walk_snoc (walk_cons he (walk_cons hxi' (cycle_segment c hc i j))) hjb
  have hmin := h.2 (forwardDistance i j+1+1+1) (by omega) ⟨b,hw⟩
  have hshort := forward_window_distance h4 i j hj
  omega
end FCSullivanGraph
