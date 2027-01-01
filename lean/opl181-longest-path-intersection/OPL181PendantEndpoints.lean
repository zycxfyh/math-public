import OPL181PendantGraph
import PendantFullLift

namespace OPL181

/-- Orient the six old support lists exactly as certified. -/
def routeFirst (i : Fin 6) : Fin 3 :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | _ => 1

def routeLast (i : Fin 6) : Fin 3 :=
  match i.val with
  | 0 => 1
  | _ => 2

theorem route_attachments_ne (i : Fin 6) : routeFirst i≠routeLast i := by
  have h : ∀ j∈List.finRange 6, routeFirst j≠routeLast j := by decide
  exact h i (List.mem_finRange i)

private theorem endpoints_split {α : Type*} (p : List α) (a b : α)
    (hlen : 2≤p.length) (hh : p.head?=some a) (hl : p.getLast?=some b) :
    ∃ mid, p=(a::mid)++[b] := by
  obtain ⟨tail,he⟩ := List.head?_eq_some_iff.mp hh
  rw [he] at hlen hl
  have ht : tail≠[] := by
    intro he
    rw [he] at hlen
    simp at hlen
  rw [List.getLast?_cons_of_ne_nil ht] at hl
  obtain ⟨mid,hm⟩ := List.getLast?_eq_some_iff.mp hl
  refine ⟨mid,he.trans ?_⟩
  simpa only [List.cons_append] using congrArg (List.cons a) hm

theorem route1_ends :
    ∃ mid, concreteRoute1=(tipEmbedding 0::mid)++[tipEmbedding 1] := by
  apply endpoints_split
  · have h := concreteRoute1_length
    omega
  · rfl
  · let b0 : List ExpandedVertex := [liftIV 115,liftIV 114,liftIV 113,liftIV 112,liftIV 111,liftIV 110,liftIV 109,liftIV 108,liftIV 107,liftIV 106,liftIV 105,liftIV 104,liftIV 103,liftIV 102,liftIV 101,liftIV 100,liftIV 99,liftIV 98,liftCV 9,liftIV 21]
    let b1 : List ExpandedVertex := [liftIV 20,liftIV 19,liftIV 18,liftIV 17,liftIV 16,liftIV 15,liftIV 14,liftIV 13,liftCV 1,liftIV 2,liftIV 1,liftIV 0,liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9]
    let b2 : List ExpandedVertex := [liftIV 10,liftIV 11,liftIV 12,liftCV 8,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59]
    let b3 : List ExpandedVertex := [liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43]
    let b4 : List ExpandedVertex := [liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36]
    let b5 : List ExpandedVertex := [liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128]
    let b6 : List ExpandedVertex := [liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147]
    change (b0++(b1++(b2++(b3++(b4++(b5++b6)))))).getLast?=some (tipEmbedding 1)
    simp only [List.getLast?_append] <;> rfl

theorem route2_ends :
    ∃ mid, concreteRoute2=(tipEmbedding 0::mid)++[tipEmbedding 2] := by
  apply endpoints_split
  · have h := concreteRoute2_length
    omega
  · rfl
  · let b0 : List ExpandedVertex := [liftIV 115,liftIV 114,liftIV 113,liftIV 112,liftIV 111,liftIV 110,liftIV 109,liftIV 108,liftIV 107,liftIV 106,liftIV 105,liftIV 104,liftIV 103,liftIV 102,liftIV 101,liftIV 100,liftIV 99,liftIV 98,liftCV 9,liftIV 21]
    let b1 : List ExpandedVertex := [liftIV 20,liftIV 19,liftIV 18,liftIV 17,liftIV 16,liftIV 15,liftIV 14,liftIV 13,liftCV 1,liftIV 2,liftIV 1,liftIV 0,liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9]
    let b2 : List ExpandedVertex := [liftIV 10,liftIV 11,liftIV 12,liftCV 8,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59]
    let b3 : List ExpandedVertex := [liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 90,liftIV 89,liftIV 88,liftIV 87,liftIV 86,liftIV 85,liftIV 84,liftIV 83,liftIV 82,liftIV 81]
    let b4 : List ExpandedVertex := [liftIV 80,liftIV 79,liftIV 78,liftIV 77,liftIV 76,liftIV 75,liftIV 74,liftCV 14,liftCV 2,liftIV 24,liftIV 25,liftIV 26,liftIV 27,liftIV 28,liftIV 29,liftIV 30,liftIV 31,liftIV 32,liftCV 10,liftIV 67]
    let b5 : List ExpandedVertex := [liftIV 68,liftCV 12,liftIV 41,liftIV 40,liftIV 39,liftIV 38,liftIV 37,liftIV 36,liftIV 35,liftIV 34,liftIV 33,liftCV 3,liftCV 16,liftIV 148,liftIV 149,liftIV 150,liftIV 151,liftIV 152,liftIV 153,liftIV 154]
    let b6 : List ExpandedVertex := [liftIV 155,liftIV 156,liftIV 157,liftIV 158,liftIV 159,liftIV 160,liftIV 161,liftIV 162,liftIV 163,liftIV 164,liftIV 165,liftIV 166,liftIV 167,liftIV 168,liftIV 169,liftIV 170,liftIV 171,liftIV 172,liftIV 173]
    change (b0++(b1++(b2++(b3++(b4++(b5++b6)))))).getLast?=some (tipEmbedding 2)
    simp only [List.getLast?_append] <;> rfl

theorem route3_ends :
    ∃ mid, concreteRoute3=(tipEmbedding 1::mid)++[tipEmbedding 2] := by
  apply endpoints_split
  · have h := concreteRoute3_length
    omega
  · rfl
  · let b0 : List ExpandedVertex := [liftIV 147,liftIV 146,liftIV 145,liftIV 144,liftIV 143,liftIV 142,liftIV 141,liftIV 140,liftIV 139,liftIV 138,liftIV 137,liftIV 136,liftIV 135,liftIV 134,liftIV 133,liftIV 132,liftIV 131,liftIV 130,liftIV 129,liftIV 128]
    let b1 : List ExpandedVertex := [liftIV 127,liftIV 126,liftIV 125,liftIV 124,liftIV 123,liftIV 122,liftIV 121,liftIV 120,liftIV 119,liftIV 118,liftIV 117,liftIV 116,liftCV 11,liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63]
    let b2 : List ExpandedVertex := [liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 4,liftIV 42,liftIV 43]
    let b3 : List ExpandedVertex := [liftIV 44,liftIV 45,liftIV 46,liftCV 13,liftCV 1,liftIV 13,liftIV 14,liftIV 15,liftIV 16,liftIV 17,liftIV 18,liftIV 19,liftIV 20,liftIV 21,liftCV 9,liftCV 8,liftIV 12,liftIV 11,liftIV 10,liftIV 9]
    let b4 : List ExpandedVertex := [liftIV 8,liftIV 7,liftIV 6,liftIV 5,liftIV 4,liftIV 3,liftCV 0,liftCV 14,liftCV 2,liftIV 24,liftIV 25,liftIV 26,liftIV 27,liftIV 28,liftIV 29,liftIV 30,liftIV 31,liftIV 32,liftCV 10,liftIV 67]
    let b5 : List ExpandedVertex := [liftIV 68,liftCV 12,liftIV 41,liftIV 40,liftIV 39,liftIV 38,liftIV 37,liftIV 36,liftIV 35,liftIV 34,liftIV 33,liftCV 3,liftCV 16,liftIV 148,liftIV 149,liftIV 150,liftIV 151,liftIV 152,liftIV 153,liftIV 154]
    let b6 : List ExpandedVertex := [liftIV 155,liftIV 156,liftIV 157,liftIV 158,liftIV 159,liftIV 160,liftIV 161,liftIV 162,liftIV 163,liftIV 164,liftIV 165,liftIV 166,liftIV 167,liftIV 168,liftIV 169,liftIV 170,liftIV 171,liftIV 172,liftIV 173]
    change (b0++(b1++(b2++(b3++(b4++(b5++b6)))))).getLast?=some (tipEmbedding 2)
    simp only [List.getLast?_append] <;> rfl

theorem route4_ends :
    ∃ mid, concreteRoute4=(tipEmbedding 1::mid)++[tipEmbedding 2] := by
  apply endpoints_split
  · have h := concreteRoute4_length
    omega
  · rfl
  · let b0 : List ExpandedVertex := [liftIV 147,liftIV 146,liftIV 145,liftIV 144,liftIV 143,liftIV 142,liftIV 141,liftIV 140,liftIV 139,liftIV 138,liftIV 137,liftIV 136,liftIV 135,liftIV 134,liftIV 133,liftIV 132,liftIV 131,liftIV 130,liftIV 129,liftIV 128]
    let b1 : List ExpandedVertex := [liftIV 127,liftIV 126,liftIV 125,liftIV 124,liftIV 123,liftIV 122,liftIV 121,liftIV 120,liftIV 119,liftIV 118,liftIV 117,liftIV 116,liftCV 11,liftCV 12,liftIV 41,liftIV 40,liftIV 39,liftIV 38,liftIV 37,liftIV 36]
    let b2 : List ExpandedVertex := [liftIV 35,liftIV 34,liftIV 33,liftCV 3,liftIV 23,liftIV 22,liftCV 2,liftIV 24,liftIV 25,liftIV 26,liftIV 27,liftIV 28,liftIV 29,liftIV 30,liftIV 31,liftIV 32,liftCV 10,liftCV 4,liftIV 42,liftIV 43]
    let b3 : List ExpandedVertex := [liftIV 44,liftIV 45,liftIV 46,liftCV 13,liftCV 1,liftIV 13,liftIV 14,liftIV 15,liftIV 16,liftIV 17,liftIV 18,liftIV 19,liftIV 20,liftIV 21,liftCV 9,liftCV 8,liftIV 12,liftIV 11,liftIV 10,liftIV 9]
    let b4 : List ExpandedVertex := [liftIV 8,liftIV 7,liftIV 6,liftIV 5,liftIV 4,liftIV 3,liftCV 0,liftCV 14,liftIV 74,liftIV 75,liftIV 76,liftIV 77,liftIV 78,liftIV 79,liftIV 80,liftIV 81,liftIV 82,liftIV 83,liftIV 84,liftIV 85]
    let b5 : List ExpandedVertex := [liftIV 86,liftIV 87,liftIV 88,liftIV 89,liftIV 90,liftCV 17,liftIV 97,liftIV 96,liftIV 95,liftIV 94,liftIV 93,liftIV 92,liftCV 16,liftIV 148,liftIV 149,liftIV 150,liftIV 151,liftIV 152,liftIV 153,liftIV 154]
    let b6 : List ExpandedVertex := [liftIV 155,liftIV 156,liftIV 157,liftIV 158,liftIV 159,liftIV 160,liftIV 161,liftIV 162,liftIV 163,liftIV 164,liftIV 165,liftIV 166,liftIV 167,liftIV 168,liftIV 169,liftIV 170,liftIV 171,liftIV 172,liftIV 173]
    change (b0++(b1++(b2++(b3++(b4++(b5++b6)))))).getLast?=some (tipEmbedding 2)
    simp only [List.getLast?_append] <;> rfl

theorem route5_ends :
    ∃ mid, concreteRoute5=(tipEmbedding 1::mid)++[tipEmbedding 2] := by
  apply endpoints_split
  · have h := concreteRoute5_length
    omega
  · rfl
  · let b0 : List ExpandedVertex := [liftIV 147,liftIV 146,liftIV 145,liftIV 144,liftIV 143,liftIV 142,liftIV 141,liftIV 140,liftIV 139,liftIV 138,liftIV 137,liftIV 136,liftIV 135,liftIV 134,liftIV 133,liftIV 132,liftIV 131,liftIV 130,liftIV 129,liftIV 128]
    let b1 : List ExpandedVertex := [liftIV 127,liftIV 126,liftIV 125,liftIV 124,liftIV 123,liftIV 122,liftIV 121,liftIV 120,liftIV 119,liftIV 118,liftIV 117,liftIV 116,liftCV 11,liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63]
    let b2 : List ExpandedVertex := [liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 4,liftIV 42,liftIV 43]
    let b3 : List ExpandedVertex := [liftIV 44,liftIV 45,liftIV 46,liftCV 13,liftCV 1,liftIV 13,liftIV 14,liftIV 15,liftIV 16,liftIV 17,liftIV 18,liftIV 19,liftIV 20,liftIV 21,liftCV 9,liftCV 8,liftIV 12,liftIV 11,liftIV 10,liftIV 9]
    let b4 : List ExpandedVertex := [liftIV 8,liftIV 7,liftIV 6,liftIV 5,liftIV 4,liftIV 3,liftCV 0,liftCV 14,liftIV 74,liftIV 75,liftIV 76,liftIV 77,liftIV 78,liftIV 79,liftIV 80,liftIV 81,liftIV 82,liftIV 83,liftIV 84,liftIV 85]
    let b5 : List ExpandedVertex := [liftIV 86,liftIV 87,liftIV 88,liftIV 89,liftIV 90,liftCV 17,liftIV 97,liftIV 96,liftIV 95,liftIV 94,liftIV 93,liftIV 92,liftCV 16,liftIV 148,liftIV 149,liftIV 150,liftIV 151,liftIV 152,liftIV 153,liftIV 154]
    let b6 : List ExpandedVertex := [liftIV 155,liftIV 156,liftIV 157,liftIV 158,liftIV 159,liftIV 160,liftIV 161,liftIV 162,liftIV 163,liftIV 164,liftIV 165,liftIV 166,liftIV 167,liftIV 168,liftIV 169,liftIV 170,liftIV 171,liftIV 172,liftIV 173]
    change (b0++(b1++(b2++(b3++(b4++(b5++b6)))))).getLast?=some (tipEmbedding 2)
    simp only [List.getLast?_append] <;> rfl

theorem route6_ends :
    ∃ mid, concreteRoute6=(tipEmbedding 1::mid)++[tipEmbedding 2] := by
  apply endpoints_split
  · have h := concreteRoute6_length
    omega
  · rfl
  · let b0 : List ExpandedVertex := [liftIV 147,liftIV 146,liftIV 145,liftIV 144,liftIV 143,liftIV 142,liftIV 141,liftIV 140,liftIV 139,liftIV 138,liftIV 137,liftIV 136,liftIV 135,liftIV 134,liftIV 133,liftIV 132,liftIV 131,liftIV 130,liftIV 129,liftIV 128]
    let b1 : List ExpandedVertex := [liftIV 127,liftIV 126,liftIV 125,liftIV 124,liftIV 123,liftIV 122,liftIV 121,liftIV 120,liftIV 119,liftIV 118,liftIV 117,liftIV 116,liftCV 11,liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63]
    let b2 : List ExpandedVertex := [liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 4,liftIV 42,liftIV 43]
    let b3 : List ExpandedVertex := [liftIV 44,liftIV 45,liftIV 46,liftCV 13,liftIV 69,liftIV 70,liftIV 71,liftIV 72,liftIV 73,liftCV 17,liftIV 90,liftIV 89,liftIV 88,liftIV 87,liftIV 86,liftIV 85,liftIV 84,liftIV 83,liftIV 82,liftIV 81]
    let b4 : List ExpandedVertex := [liftIV 80,liftIV 79,liftIV 78,liftIV 77,liftIV 76,liftIV 75,liftIV 74,liftCV 14,liftCV 2,liftIV 24,liftIV 25,liftIV 26,liftIV 27,liftIV 28,liftIV 29,liftIV 30,liftIV 31,liftIV 32,liftCV 10,liftIV 67]
    let b5 : List ExpandedVertex := [liftIV 68,liftCV 12,liftIV 41,liftIV 40,liftIV 39,liftIV 38,liftIV 37,liftIV 36,liftIV 35,liftIV 34,liftIV 33,liftCV 3,liftCV 16,liftIV 148,liftIV 149,liftIV 150,liftIV 151,liftIV 152,liftIV 153,liftIV 154]
    let b6 : List ExpandedVertex := [liftIV 155,liftIV 156,liftIV 157,liftIV 158,liftIV 159,liftIV 160,liftIV 161,liftIV 162,liftIV 163,liftIV 164,liftIV 165,liftIV 166,liftIV 167,liftIV 168,liftIV 169,liftIV 170,liftIV 171,liftIV 172,liftIV 173]
    change (b0++(b1++(b2++(b3++(b4++(b5++b6)))))).getLast?=some (tipEmbedding 2)
    simp only [List.getLast?_append] <;> rfl

theorem routeAt_ends (i : Fin 6) :
    ∃ mid, concreteRouteAt i=(tipEmbedding (routeFirst i)::mid)++[tipEmbedding (routeLast i)] := by
  have h : ∀ j∈List.finRange 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide
  rcases h i (List.mem_finRange i) with hi|hi|hi|hi|hi|hi
  · subst i
    exact route1_ends
  · subst i
    exact route2_ends
  · subst i
    exact route3_ends
  · subst i
    exact route4_ends
  · subst i
    exact route5_ends
  · subst i
    exact route6_ends

end OPL181
