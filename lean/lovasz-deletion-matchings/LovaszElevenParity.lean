import LovaszElevenCoordinates
namespace LovaszMin.ElevenParity
open ElevenCount ElevenPair ElevenCoordinates BasisCatalog FourGenericPrune

def len (s : Bool) : Nat := if s then 9 else 11
def root (s c : Bool) : W := if c then 0 else if s then 8 else 10
def adjacentPair (a b u v : W) : Bool := (u==a && v==b)||(u==b && v==a)
def baseB (s : Bool) (u v : W) : Bool :=
  (decide (u.val<len s ∧ v.val<len s ∧ (u.val+1=v.val∨v.val+1=u.val))) ||
  (s && adjacentPair 9 10 u v)
def graph (s : Bool) (extra : List (W×W)) : Graph 11 where
  adj u v := (u != v) && (baseB s u v || extra.any (fun (a,b)=>adjacentPair a b u v))
  symm u v := by
    have hpair (a b : W) : adjacentPair a b u v=adjacentPair a b v u := by
      unfold adjacentPair; ac_rfl
    have hb : baseB s u v=baseB s v u := by
      unfold baseB
      rw [hpair]
      congr 2
      apply propext
      tauto
    have he : extra.any (fun p=>adjacentPair p.1 p.2 u v)=extra.any (fun p=>adjacentPair p.1 p.2 v u) := by
      congr 1; funext p; exact hpair p.1 p.2
    rw [hb,he, bne_comm]
  loopless u := by simp

def baseMate (s c : Bool) (u : W) : W :=
  if u=root s c then u else
  if s && decide (u.val≥9) then if u=9 then 10 else 9 else
  if (u.val%2=1)==c then ⟨(u.val+1)%11,Nat.mod_lt _ (by decide)⟩ else ⟨u.val-1,by omega⟩

def parity (u : W) : Bool := u.val%2==1

def chordMate (s : Bool) (a b u : W) : W :=
  if u=a then b else if u=b then a else
  if a<u∧u<b then
    if parity u=parity a then ⟨u.val-1,by omega⟩ else ⟨(u.val+1)%11,by omega⟩
  else baseMate s (parity a) u

def crossMate (a b : W) (sw : Bool) (u : W) : W :=
  let x : W := if sw then 10 else 9
  let y : W := if sw then 9 else 10
  if u=a then x else if u=b then y else if u=x then a else if u=y then b else
  if a<u∧u<b then
    if parity u=parity a then ⟨u.val-1,by omega⟩ else ⟨(u.val+1)%11,by omega⟩
  else baseMate true (parity a) u

theorem base_good : ∀ s c,matchingB (graph s []) (some (root s c)) (baseMate s c)=true := by decide +kernel

theorem chord_good : ∀ (s:Bool)(a b:W),a.val+1<b.val→b.val<len s→parity a≠parity b→
    matchingB (graph s [(a,b)]) (some (root s (parity a))) (chordMate s a b)=true ∧
    chordMate s a b a≠baseMate s (parity a) a := by decide +kernel

theorem cross_good : ∀ (a b:W)(sw:Bool),a<b→b.val<9→parity a≠parity b→
    let x:W:=if sw then 10 else 9
    let y:W:=if sw then 9 else 10
    matchingB (graph true [(x,a),(y,b)]) (some (root true (parity a))) (crossMate a b sw)=true ∧
    crossMate a b sw a≠baseMate true (parity a) a := by decide +kernel

/-- Monotonicity between the explicit finite graph and its actual original
coordinate graph. No match search and no unproved finite oracle. -/
theorem graph_le {s : Bool} {extra : List (W×W)} {G : Graph 11}
    (hb : ∀ u v,baseB s u v=true→G.adj u v=true)
    (he : ∀ a b,(a,b)∈extra→G.adj a b=true) :
    ∀ u v,(graph s extra).adj u v=true→G.adj u v=true := by
  intro u v huv
  simp only [graph,Bool.and_eq_true,Bool.or_eq_true] at huv
  rcases huv.2 with h|h
  · exact hb u v h
  · obtain ⟨⟨a,b⟩,hm,hp⟩ := List.any_eq_true.mp h
    simp only [adjacentPair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hp
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact he _ _ hm
    · exact adj_symm (he _ _ hm)

theorem base_actual {q:Test→W}{g:Graph 11}{ms:Test→W→W}
    (hm:∀ i,Matching g (some (q i)) (ms i)) {i j:Test} {e:Equiv.Perm W}{s:Bool}
    (h:CoordShape q ms i j e (len s)) :
    ∀ u v,baseB s u v=true→(encode e.symm (decode g)).adj u v=true := by
  obtain ⟨_,h0,hL,h1,hpath,hpair⟩:=h
  have hstep (k:Nat)(hk:k+1<len s) : g.adj (e ⟨k,by cases s <;> simp [len] at hk <;> omega⟩) (e ⟨k+1,by cases s <;> simp [len] at hk <;> omega⟩)=true := by
    have hkn:k+1<11:=by cases s <;> simp [len] at hk <;> omega
    let a:W:=⟨k,by omega⟩
    let b:W:=⟨k+1,hkn⟩
    let c:=if k%2=0 then i else j
    have hh:=hpath k hk hkn
    have hd:some (q c)≠some (e a):=by
      intro he
      have hf:ms c (e a)=e a:=(hm c).1 _ he
      rw [hh] at hf
      have he':b=a:=e.injective hf
      have hv:=congrArg Fin.val he'
      simp [a,b] at hv
    have hh':ms c (e a)=e b:=hh
    rw [←hh']; exact (hm c).2 _ hd |>.2.2
  intro u v huv
  apply (encode_relabel_adj e g u v).mpr
  simp only [baseB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at huv
  rcases huv with ⟨hu,hv,h⟩|⟨hs,h⟩
  · rcases h with h|h
    · have hh:=hstep u.val (by omega)
      convert hh using 2 <;> apply Fin.ext <;> simp_all
    · apply adj_symm
      have hh:=hstep v.val (by omega)
      convert hh using 2 <;> apply Fin.ext <;> simp_all
  · have hp:=hpair (by simp [len,hs])
    have hd:some (q i)≠some (e 9):=by
      intro he
      have hh:ms i (e 9)=e 9:=(hm i).1 _ he
      rw [hp.1] at hh
      exact (by decide:(10:W)≠9) (e.injective hh)
    have hed:=((hm i).2 (e 9) hd).2.2
    rw [hp.1] at hed
    simp only [adjacentPair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hed
    · exact adj_symm hed

#print axioms base_good
#print axioms chord_good
#print axioms cross_good
#print axioms base_actual
end LovaszMin.ElevenParity
