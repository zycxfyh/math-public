/- The 40 representative words and explicit base-3 normalization. All
   concrete coverage certificates are separately checked, not trusted. -/
import FCSSWSevenTreePilot

namespace FCSSWSevenCert
open FCSSWStrictCycle FCSSWSeven

abbrev RepId := Fin 40

def representativeWords : Vector Word 40 :=
  #v[#v[0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,1],
    #v[0,0,0,0,0,1,1],
    #v[0,0,0,0,0,1,2],
    #v[0,0,0,0,1,0,1],
    #v[0,0,0,0,1,0,2],
    #v[0,0,0,0,1,1,1],
    #v[0,0,0,0,1,1,2],
    #v[0,0,0,0,1,2,1],
    #v[0,0,0,1,0,0,1],
    #v[0,0,0,1,0,0,2],
    #v[0,0,0,1,0,1,1],
    #v[0,0,0,1,0,1,2],
    #v[0,0,0,1,0,2,1],
    #v[0,0,0,1,0,2,2],
    #v[0,0,0,1,1,1,2],
    #v[0,0,0,1,1,2,1],
    #v[0,0,0,1,1,2,2],
    #v[0,0,0,1,2,1,2],
    #v[0,0,0,1,2,2,1],
    #v[0,0,1,0,0,1,1],
    #v[0,0,1,0,0,1,2],
    #v[0,0,1,0,0,2,2],
    #v[0,0,1,0,1,0,1],
    #v[0,0,1,0,1,0,2],
    #v[0,0,1,0,1,1,2],
    #v[0,0,1,0,1,2,1],
    #v[0,0,1,0,1,2,2],
    #v[0,0,1,0,2,0,1],
    #v[0,0,1,0,2,1,1],
    #v[0,0,1,0,2,1,2],
    #v[0,0,1,0,2,2,1],
    #v[0,0,1,1,0,2,1],
    #v[0,0,1,1,0,2,2],
    #v[0,0,1,2,0,1,2],
    #v[0,0,1,2,0,2,1],
    #v[0,0,1,2,1,2,1],
    #v[0,1,0,1,0,1,2],
    #v[0,1,0,1,2,0,2],
    #v[0,1,0,2,0,1,2]]

def repWord (j : RepId) : Word := representativeWords[j.val]'j.isLt

def encodeWordNat (w : Word) : Nat :=
  (wordAt w 0).val+3*(wordAt w 1).val+9*(wordAt w 2).val+27*(wordAt w 3).val+81*(wordAt w 4).val+243*(wordAt w 5).val+729*(wordAt w 6).val

def encodeWord (w : Word) : Fin 2187 := ⟨encodeWordNat w,by
  have h0 := (wordAt w 0).isLt
  have h1 := (wordAt w 1).isLt
  have h2 := (wordAt w 2).isLt
  have h3 := (wordAt w 3).isLt
  have h4 := (wordAt w 4).isLt
  have h5 := (wordAt w 5).isLt
  have h6 := (wordAt w 6).isLt
  unfold encodeWordNat
  omega⟩

def digit (m : Fin 2187) (i : P7) : Hue :=
  ⟨(m.val / 3^i.val) % 3,Nat.mod_lt _ (by decide)⟩

theorem position_seven : ∀ i : P7, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 :=
  by decide

theorem digit_encode (w : Word) (i : P7) : digit (encodeWord w) i=wordAt w i := by
  have h0 := (wordAt w 0).isLt
  have h1 := (wordAt w 1).isLt
  have h2 := (wordAt w 2).isLt
  have h3 := (wordAt w 3).isLt
  have h4 := (wordAt w 4).isLt
  have h5 := (wordAt w 5).isLt
  have h6 := (wordAt w 6).isLt
  rcases position_seven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply Fin.ext
  · change ((wordAt w 0).val+3*(wordAt w 1).val+9*(wordAt w 2).val+27*(wordAt w 3).val+81*(wordAt w 4).val+243*(wordAt w 5).val+729*(wordAt w 6).val) / 1 % 3 = (wordAt w 0).val
    omega
  · change ((wordAt w 0).val+3*(wordAt w 1).val+9*(wordAt w 2).val+27*(wordAt w 3).val+81*(wordAt w 4).val+243*(wordAt w 5).val+729*(wordAt w 6).val) / 3 % 3 = (wordAt w 1).val
    omega
  · change ((wordAt w 0).val+3*(wordAt w 1).val+9*(wordAt w 2).val+27*(wordAt w 3).val+81*(wordAt w 4).val+243*(wordAt w 5).val+729*(wordAt w 6).val) / 9 % 3 = (wordAt w 2).val
    omega
  · change ((wordAt w 0).val+3*(wordAt w 1).val+9*(wordAt w 2).val+27*(wordAt w 3).val+81*(wordAt w 4).val+243*(wordAt w 5).val+729*(wordAt w 6).val) / 27 % 3 = (wordAt w 3).val
    omega
  · change ((wordAt w 0).val+3*(wordAt w 1).val+9*(wordAt w 2).val+27*(wordAt w 3).val+81*(wordAt w 4).val+243*(wordAt w 5).val+729*(wordAt w 6).val) / 81 % 3 = (wordAt w 4).val
    omega
  · change ((wordAt w 0).val+3*(wordAt w 1).val+9*(wordAt w 2).val+27*(wordAt w 3).val+81*(wordAt w 4).val+243*(wordAt w 5).val+729*(wordAt w 6).val) / 243 % 3 = (wordAt w 5).val
    omega
  · change ((wordAt w 0).val+3*(wordAt w 1).val+9*(wordAt w 2).val+27*(wordAt w 3).val+81*(wordAt w 4).val+243*(wordAt w 5).val+729*(wordAt w 6).val) / 729 % 3 = (wordAt w 6).val
    omega

def permutations : Vector (Vector Hue 3) 6 :=
  #v[#v[0,1,2],#v[0,2,1],#v[1,0,2],#v[1,2,0],#v[2,0,1],#v[2,1,0]]

def renameHue (p : Fin 6) (k : Hue) : Hue :=
  (permutations[p.val]'p.isLt)[k.val]'k.isLt

theorem rename_injective (p : Fin 6) : Function.Injective (renameHue p) := by
  have tab : ∀ p : Fin 6, ∀ a b : Hue, renameHue p a=renameHue p b → a=b := by decide
  exact tab p

def vertexIndex (r : P7) (rev : Bool) (i : P7) : P7 :=
  if rev then r-i else r+i

def arcIndex (r : P7) (rev : Bool) (i : P7) : P7 :=
  if rev then r-i-1 else r+i

theorem vertex_index_injective (r : P7) (rev : Bool) :
    Function.Injective (vertexIndex r rev) := by
  have tab : ∀ r : P7, ∀ rev : Bool, ∀ a b : P7,
      vertexIndex r rev a=vertexIndex r rev b → a=b := by decide
  exact tab r rev

theorem vertex_step_forward : ∀ r i : P7,
    vertexIndex r false (i+1)=vertexIndex r false i+1 := by decide

theorem reverse_start : ∀ r i : P7,
    vertexIndex r true (i+1)=arcIndex r true i := by decide

theorem reverse_end : ∀ r i : P7,
    vertexIndex r true i=arcIndex r true i+1 := by decide

structure NormWitness where
  rep : RepId
  r : P7
  rev : Bool
  perm : Fin 6

def decodeNorm (k : Nat) : NormWitness :=
  ⟨⟨k%40,Nat.mod_lt _ (by decide)⟩,
   ⟨(k/40)%7,Nat.mod_lt _ (by decide)⟩,
   decide ((k/280)%2=1),
   ⟨(k/560)%6,Nat.mod_lt _ (by decide)⟩⟩

def normOK (m : Fin 2187) (q : NormWitness) : Bool :=
  decide (∀ i : P7, wordAt (repWord q.rep) i =
    renameHue q.perm (digit m (arcIndex q.r q.rev i)))

def normGroup (base : Nat) {n : Nat} (h : base+n≤2187)
    (data : Vector Nat n) : Prop :=
  ∀ i : Fin n,
    normOK ⟨base+i.val,by have hi := i.isLt; omega⟩
      (decodeNorm (data[i.val]'i.isLt))=true

theorem norm_group_covers {base n : Nat} (h : base+n≤2187)
    (data : Vector Nat n) (hc : normGroup base h data)
    (m : Fin 2187) (hlo : base≤m.val) (hhi : m.val<base+n) :
    ∃ q, normOK m q=true := by
  let i : Fin n := ⟨m.val-base,by omega⟩
  have he : (⟨base+i.val,by have hi := i.isLt; omega⟩ : Fin 2187)=m :=
    Fin.ext (by dsimp [i]; omega)
  have hh := hc i
  change normOK ⟨base+i.val,_⟩ (decodeNorm (data[i.val]'i.isLt))=true at hh
  rw [he] at hh
  exact ⟨_,hh⟩

theorem norm_word_of_digits (w : Word)
    (hc : ∃ q, normOK (encodeWord w) q=true) :
    ∃ q : NormWitness, ∀ i : P7, wordAt (repWord q.rep) i =
      renameHue q.perm (wordAt w (arcIndex q.r q.rev i)) := by
  obtain ⟨q,hq⟩ := hc
  refine ⟨q,?_⟩
  have hh : ∀ i : P7, wordAt (repWord q.rep) i =
      renameHue q.perm (digit (encodeWord w) (arcIndex q.r q.rev i)) := by
    simpa only [normOK,decide_eq_true_eq] using hq
  intro i
  simpa only [digit_encode] using hh i

-- Reuse the native pilot certificate; no kernel re-evaluation of its tree.
theorem pilot_rep_checked : checkWord (repWord 2) pilotTree=true := pilot_checked

end FCSSWSevenCert
