import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {p n : ℕ}
def rawSigned (g : Fin p → G) : List G := List.ofFn g ++ List.ofFn (fun i => -(g i))
def rawBall (g : Fin p → G) : List G :=
  let A := rawSigned g
  0 :: (A ++ A.flatMap (fun a => A.map (fun b => a+b)))
omit [DecidableEq G] in
theorem rawSigned_mem (g : Fin p → G) (x : G) : x ∈ rawSigned g ↔ x ∈ SignedK g := by
  simp only [rawSigned,List.mem_append,List.mem_ofFn, SignedK,Set.mem_ofPred_eq]
  rw [exists_or]
  simp only [eq_comm]

theorem rawBall_mem (g : Fin p → G) (x : G) : x ∈ rawBall g ↔ Ball2 (SignedK g) x := by
  simp only [rawBall,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map,
    rawSigned_mem,Ball2]

def fastReject (g : Fin p → G) (i j : Fin p) (x : G) : Bool :=
  let B := rawBall g
  !(B.any (fun y => decide (y=x) || decide (y=x+g j) ||
          decide (y=x-g i) || decide (y=x+g j-g i)))

theorem fastReject_iff (g : Fin p → G) (i j : Fin p) (x : G) :
    fastReject g i j x = true ↔ checkRejectK g i j x = true := by
  rw [checkRejectK_iff]
  let f := fun y : G => decide (y=x) || decide (y=x+g j) ||
          decide (y=x-g i) || decide (y=x+g j-g i)
  change (!(List.any (rawBall g) f)) = true ↔ ¬ PointK g i j x
  have heq : List.any (rawBall g) f = true ↔ PointK g i j x := by
    rw [List.any_eq_true,pointK_four]
    simp only [f,Bool.or_eq_true_iff,decide_eq_true_eq,Four,← rawBall_mem]
    constructor
    · rintro ⟨y,hy,((h0|h1)|h2)|h3⟩
      · exact Or.inl (h0 ▸ hy)
      · exact Or.inr (Or.inl (h1 ▸ hy))
      · exact Or.inr (Or.inr (Or.inl (h2 ▸ hy)))
      · exact Or.inr (Or.inr (Or.inr (h3 ▸ hy)))
    · intro hx
      rcases hx with h0|h1|h2|h3
      · exact ⟨x,h0,by simp⟩
      · exact ⟨x+g j,h1,by simp⟩
      · exact ⟨x-g i,h2,by simp⟩
      · exact ⟨x+g j-g i,h3,by simp⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr heq

def fastRow3 (d : Fin n → G) (a : Fin n) (r : RejectRow3 n) : Bool :=
  fastReject (d ∘ tuple3 a r.b r.c) r.i r.j (d r.x)

theorem fastRows3_sound (d : Fin n → G) (a : Fin n) (rows : List (RejectRow3 n))
    (h : rows.all (fastRow3 d a) = true) : rows.all (checkRow3 d a) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact (fastReject_iff _ _ _ _).mp (List.all_eq_true.mp h r hr)
end
#print axioms fastRows3_sound
end Erdos934.AbelianSix
