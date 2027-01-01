import OPL181ExpandedLiftSupport

namespace OPL181

def concreteRoute1 : List ExpandedVertex :=
  ([liftIV 115,liftIV 114,liftIV 113,liftIV 112,liftIV 111,liftIV 110,liftIV 109,liftIV 108,liftIV 107,liftIV 106,liftIV 105,liftIV 104,liftIV 103,liftIV 102,liftIV 101,liftIV 100,liftIV 99,liftIV 98,liftCV 9,liftIV 21,liftIV 20,liftIV 19,liftIV 18,liftIV 17,liftIV 16,liftIV 15,liftIV 14,liftIV 13,liftCV 1,liftIV 2,liftIV 1,liftIV 0,liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9,liftIV 10,liftIV 11,liftIV 12,liftCV 8,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)

theorem concreteRoute1_chain : concreteRoute1.IsChain expandedAdj := by
  have h0 : ([liftIV 115,liftIV 114,liftIV 113,liftIV 112,liftIV 111,liftIV 110,liftIV 109,liftIV 108,liftIV 107,liftIV 106,liftIV 105,liftIV 104,liftIV 103,liftIV 102,liftIV 101,liftIV 100,liftIV 99,liftIV 98,liftCV 9] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 26 true
    have he : fullChainVertices 26 true = ([liftIV 115,liftIV 114,liftIV 113,liftIV 112,liftIV 111,liftIV 110,liftIV 109,liftIV 108,liftIV 107,liftIV 106,liftIV 105,liftIV 104,liftIV 103,liftIV 102,liftIV 101,liftIV 100,liftIV 99,liftIV 98,liftCV 9] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h1 : ([liftCV 9,liftIV 21,liftIV 20,liftIV 19,liftIV 18,liftIV 17,liftIV 16,liftIV 15,liftIV 14,liftIV 13,liftCV 1] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 3 true
    have he : fullChainVertices 3 true = ([liftCV 9,liftIV 21,liftIV 20,liftIV 19,liftIV 18,liftIV 17,liftIV 16,liftIV 15,liftIV 14,liftIV 13,liftCV 1] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h2 : ([liftCV 1,liftIV 2,liftIV 1,liftIV 0,liftCV 0] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 0 true
    have he : fullChainVertices 0 true = ([liftCV 1,liftIV 2,liftIV 1,liftIV 0,liftCV 0] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h3 : ([liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9,liftIV 10,liftIV 11,liftIV 12,liftCV 8] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 1 false
    have he : fullChainVertices 1 false = ([liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9,liftIV 10,liftIV 11,liftIV 12,liftCV 8] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h4 : ([liftCV 8,liftCV 5] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 14 true
    have he : fullChainVertices 14 true = ([liftCV 8,liftCV 5] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h5 : ([liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 13 false
    have he : fullChainVertices 13 false = ([liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h6 : ([liftCV 7,liftCV 6] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 16 true
    have he : fullChainVertices 16 true = ([liftCV 7,liftCV 6] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h7 : ([liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 18 false
    have he : fullChainVertices 18 false = ([liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h8 : ([liftCV 15,liftIV 91,liftCV 17] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 24 false
    have he : fullChainVertices 24 false = ([liftCV 15,liftIV 91,liftCV 17] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h9 : ([liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 22 true
    have he : fullChainVertices 22 true = ([liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h10 : ([liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 12 true
    have he : fullChainVertices 12 true = ([liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h11 : ([liftCV 4,liftCV 10] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 11 false
    have he : fullChainVertices 11 false = ([liftCV 4,liftCV 10] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h12 : ([liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 6 true
    have he : fullChainVertices 6 true = ([liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h13 : ([liftCV 2,liftIV 22,liftIV 23,liftCV 3] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 5 false
    have he : fullChainVertices 5 false = ([liftCV 2,liftIV 22,liftIV 23,liftCV 3] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h14 : ([liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 8 false
    have he : fullChainVertices 8 false = ([liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h15 : ([liftCV 12,liftCV 11] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 21 true
    have he : fullChainVertices 21 true = ([liftCV 12,liftCV 11] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have h16 : ([liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex).IsChain expandedAdj := by
    have h := fullChainVertices_chain 27 false
    have he : fullChainVertices 27 false = ([liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex) := by decide
    rw [he] at h
    exact h
  have joined15 := List.IsChain.append_overlap
    (l₁ := ([liftCV 12] : List ExpandedVertex)) (l₂ := ([liftCV 11] : List ExpandedVertex))
    (l₃ := ([liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h15 h16 (by simp)
  have joined14 := List.IsChain.append_overlap
    (l₁ := ([liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41] : List ExpandedVertex)) (l₂ := ([liftCV 12] : List ExpandedVertex))
    (l₃ := ([liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h14 joined15 (by simp)
  have joined13 := List.IsChain.append_overlap
    (l₁ := ([liftCV 2,liftIV 22,liftIV 23] : List ExpandedVertex)) (l₂ := ([liftCV 3] : List ExpandedVertex))
    (l₃ := ([liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h13 joined14 (by simp)
  have joined12 := List.IsChain.append_overlap
    (l₁ := ([liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24] : List ExpandedVertex)) (l₂ := ([liftCV 2] : List ExpandedVertex))
    (l₃ := ([liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h12 joined13 (by simp)
  have joined11 := List.IsChain.append_overlap
    (l₁ := ([liftCV 4] : List ExpandedVertex)) (l₂ := ([liftCV 10] : List ExpandedVertex))
    (l₃ := ([liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h11 joined12 (by simp)
  have joined10 := List.IsChain.append_overlap
    (l₁ := ([liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42] : List ExpandedVertex)) (l₂ := ([liftCV 4] : List ExpandedVertex))
    (l₃ := ([liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h10 joined11 (by simp)
  have joined9 := List.IsChain.append_overlap
    (l₁ := ([liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69] : List ExpandedVertex)) (l₂ := ([liftCV 13] : List ExpandedVertex))
    (l₃ := ([liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h9 joined10 (by simp)
  have joined8 := List.IsChain.append_overlap
    (l₁ := ([liftCV 15,liftIV 91] : List ExpandedVertex)) (l₂ := ([liftCV 17] : List ExpandedVertex))
    (l₃ := ([liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h8 joined9 (by simp)
  have joined7 := List.IsChain.append_overlap
    (l₁ := ([liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66] : List ExpandedVertex)) (l₂ := ([liftCV 15] : List ExpandedVertex))
    (l₃ := ([liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h7 joined8 (by simp)
  have joined6 := List.IsChain.append_overlap
    (l₁ := ([liftCV 7] : List ExpandedVertex)) (l₂ := ([liftCV 6] : List ExpandedVertex))
    (l₃ := ([liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h6 joined7 (by simp)
  have joined5 := List.IsChain.append_overlap
    (l₁ := ([liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57] : List ExpandedVertex)) (l₂ := ([liftCV 7] : List ExpandedVertex))
    (l₃ := ([liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h5 joined6 (by simp)
  have joined4 := List.IsChain.append_overlap
    (l₁ := ([liftCV 8] : List ExpandedVertex)) (l₂ := ([liftCV 5] : List ExpandedVertex))
    (l₃ := ([liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h4 joined5 (by simp)
  have joined3 := List.IsChain.append_overlap
    (l₁ := ([liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9,liftIV 10,liftIV 11,liftIV 12] : List ExpandedVertex)) (l₂ := ([liftCV 8] : List ExpandedVertex))
    (l₃ := ([liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h3 joined4 (by simp)
  have joined2 := List.IsChain.append_overlap
    (l₁ := ([liftCV 1,liftIV 2,liftIV 1,liftIV 0] : List ExpandedVertex)) (l₂ := ([liftCV 0] : List ExpandedVertex))
    (l₃ := ([liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9,liftIV 10,liftIV 11,liftIV 12,liftCV 8,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h2 joined3 (by simp)
  have joined1 := List.IsChain.append_overlap
    (l₁ := ([liftCV 9,liftIV 21,liftIV 20,liftIV 19,liftIV 18,liftIV 17,liftIV 16,liftIV 15,liftIV 14,liftIV 13] : List ExpandedVertex)) (l₂ := ([liftCV 1] : List ExpandedVertex))
    (l₃ := ([liftIV 2,liftIV 1,liftIV 0,liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9,liftIV 10,liftIV 11,liftIV 12,liftCV 8,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h1 joined2 (by simp)
  have joined0 := List.IsChain.append_overlap
    (l₁ := ([liftIV 115,liftIV 114,liftIV 113,liftIV 112,liftIV 111,liftIV 110,liftIV 109,liftIV 108,liftIV 107,liftIV 106,liftIV 105,liftIV 104,liftIV 103,liftIV 102,liftIV 101,liftIV 100,liftIV 99,liftIV 98] : List ExpandedVertex)) (l₂ := ([liftCV 9] : List ExpandedVertex))
    (l₃ := ([liftIV 21,liftIV 20,liftIV 19,liftIV 18,liftIV 17,liftIV 16,liftIV 15,liftIV 14,liftIV 13,liftCV 1,liftIV 2,liftIV 1,liftIV 0,liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9,liftIV 10,liftIV 11,liftIV 12,liftCV 8,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59,liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43,liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36,liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128,liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147] : List ExpandedVertex)) h0 joined1 (by simp)
  exact joined0

theorem concreteRoute1_nodup : concreteRoute1.Nodup := by
  let b0 : List ExpandedVertex := [liftIV 115,liftIV 114,liftIV 113,liftIV 112,liftIV 111,liftIV 110,liftIV 109,liftIV 108,liftIV 107,liftIV 106,liftIV 105,liftIV 104,liftIV 103,liftIV 102,liftIV 101,liftIV 100,liftIV 99,liftIV 98,liftCV 9,liftIV 21]
  let b1 : List ExpandedVertex := [liftIV 20,liftIV 19,liftIV 18,liftIV 17,liftIV 16,liftIV 15,liftIV 14,liftIV 13,liftCV 1,liftIV 2,liftIV 1,liftIV 0,liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9]
  let b2 : List ExpandedVertex := [liftIV 10,liftIV 11,liftIV 12,liftCV 8,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59]
  let b3 : List ExpandedVertex := [liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43]
  let b4 : List ExpandedVertex := [liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36]
  let b5 : List ExpandedVertex := [liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128]
  let b6 : List ExpandedVertex := [liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147]
  change (b0++(b1++(b2++(b3++(b4++(b5++b6)))))).Nodup
  have nd0 : b0.Nodup := by decide
  have nd1 : b1.Nodup := by decide
  have nd2 : b2.Nodup := by decide
  have nd3 : b3.Nodup := by decide
  have nd4 : b4.Nodup := by decide
  have nd5 : b5.Nodup := by decide
  have nd6 : b6.Nodup := by decide
  have cross0_1 : ∀ a∈b0, a∉b1 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b1) := fun a => by infer_instance
    letI : Decidable (∀ a∈b0, a∉b1) := List.decidableBAll _ _
    decide
  have cross0_2 : ∀ a∈b0, a∉b2 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b2) := fun a => by infer_instance
    letI : Decidable (∀ a∈b0, a∉b2) := List.decidableBAll _ _
    decide
  have cross0_3 : ∀ a∈b0, a∉b3 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b3) := fun a => by infer_instance
    letI : Decidable (∀ a∈b0, a∉b3) := List.decidableBAll _ _
    decide
  have cross0_4 : ∀ a∈b0, a∉b4 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b4) := fun a => by infer_instance
    letI : Decidable (∀ a∈b0, a∉b4) := List.decidableBAll _ _
    decide
  have cross0_5 : ∀ a∈b0, a∉b5 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b5) := fun a => by infer_instance
    letI : Decidable (∀ a∈b0, a∉b5) := List.decidableBAll _ _
    decide
  have cross0_6 : ∀ a∈b0, a∉b6 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b6) := fun a => by infer_instance
    letI : Decidable (∀ a∈b0, a∉b6) := List.decidableBAll _ _
    decide
  have cross1_2 : ∀ a∈b1, a∉b2 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b2) := fun a => by infer_instance
    letI : Decidable (∀ a∈b1, a∉b2) := List.decidableBAll _ _
    decide
  have cross1_3 : ∀ a∈b1, a∉b3 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b3) := fun a => by infer_instance
    letI : Decidable (∀ a∈b1, a∉b3) := List.decidableBAll _ _
    decide
  have cross1_4 : ∀ a∈b1, a∉b4 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b4) := fun a => by infer_instance
    letI : Decidable (∀ a∈b1, a∉b4) := List.decidableBAll _ _
    decide
  have cross1_5 : ∀ a∈b1, a∉b5 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b5) := fun a => by infer_instance
    letI : Decidable (∀ a∈b1, a∉b5) := List.decidableBAll _ _
    decide
  have cross1_6 : ∀ a∈b1, a∉b6 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b6) := fun a => by infer_instance
    letI : Decidable (∀ a∈b1, a∉b6) := List.decidableBAll _ _
    decide
  have cross2_3 : ∀ a∈b2, a∉b3 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b3) := fun a => by infer_instance
    letI : Decidable (∀ a∈b2, a∉b3) := List.decidableBAll _ _
    decide
  have cross2_4 : ∀ a∈b2, a∉b4 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b4) := fun a => by infer_instance
    letI : Decidable (∀ a∈b2, a∉b4) := List.decidableBAll _ _
    decide
  have cross2_5 : ∀ a∈b2, a∉b5 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b5) := fun a => by infer_instance
    letI : Decidable (∀ a∈b2, a∉b5) := List.decidableBAll _ _
    decide
  have cross2_6 : ∀ a∈b2, a∉b6 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b6) := fun a => by infer_instance
    letI : Decidable (∀ a∈b2, a∉b6) := List.decidableBAll _ _
    decide
  have cross3_4 : ∀ a∈b3, a∉b4 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b4) := fun a => by infer_instance
    letI : Decidable (∀ a∈b3, a∉b4) := List.decidableBAll _ _
    decide
  have cross3_5 : ∀ a∈b3, a∉b5 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b5) := fun a => by infer_instance
    letI : Decidable (∀ a∈b3, a∉b5) := List.decidableBAll _ _
    decide
  have cross3_6 : ∀ a∈b3, a∉b6 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b6) := fun a => by infer_instance
    letI : Decidable (∀ a∈b3, a∉b6) := List.decidableBAll _ _
    decide
  have cross4_5 : ∀ a∈b4, a∉b5 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b5) := fun a => by infer_instance
    letI : Decidable (∀ a∈b4, a∉b5) := List.decidableBAll _ _
    decide
  have cross4_6 : ∀ a∈b4, a∉b6 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b6) := fun a => by infer_instance
    letI : Decidable (∀ a∈b4, a∉b6) := List.decidableBAll _ _
    decide
  have cross5_6 : ∀ a∈b5, a∉b6 := by
    letI : DecidablePred (fun a : ExpandedVertex => a∉b6) := fun a => by infer_instance
    letI : Decidable (∀ a∈b5, a∉b6) := List.decidableBAll _ _
    decide
  have ndJoin5 : (b5++b6).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd5,nd6,?_⟩
    intro a ha v hv he
    exact (cross5_6 a ha) (by rw [he]; exact hv)
  have ndJoin4 : (b4++(b5++b6)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd4,ndJoin5,?_⟩
    intro a ha v hv he
    simp only [List.mem_append] at hv
    rcases hv with hv|hv
    · exact (cross4_5 a ha) (by rw [he]; exact hv)
    · exact (cross4_6 a ha) (by rw [he]; exact hv)
  have ndJoin3 : (b3++(b4++(b5++b6))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd3,ndJoin4,?_⟩
    intro a ha v hv he
    simp only [List.mem_append] at hv
    rcases hv with hv|hv|hv
    · exact (cross3_4 a ha) (by rw [he]; exact hv)
    · exact (cross3_5 a ha) (by rw [he]; exact hv)
    · exact (cross3_6 a ha) (by rw [he]; exact hv)
  have ndJoin2 : (b2++(b3++(b4++(b5++b6)))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd2,ndJoin3,?_⟩
    intro a ha v hv he
    simp only [List.mem_append] at hv
    rcases hv with hv|hv|hv|hv
    · exact (cross2_3 a ha) (by rw [he]; exact hv)
    · exact (cross2_4 a ha) (by rw [he]; exact hv)
    · exact (cross2_5 a ha) (by rw [he]; exact hv)
    · exact (cross2_6 a ha) (by rw [he]; exact hv)
  have ndJoin1 : (b1++(b2++(b3++(b4++(b5++b6))))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd1,ndJoin2,?_⟩
    intro a ha v hv he
    simp only [List.mem_append] at hv
    rcases hv with hv|hv|hv|hv|hv
    · exact (cross1_2 a ha) (by rw [he]; exact hv)
    · exact (cross1_3 a ha) (by rw [he]; exact hv)
    · exact (cross1_4 a ha) (by rw [he]; exact hv)
    · exact (cross1_5 a ha) (by rw [he]; exact hv)
    · exact (cross1_6 a ha) (by rw [he]; exact hv)
  have ndJoin0 : (b0++(b1++(b2++(b3++(b4++(b5++b6)))))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd0,ndJoin1,?_⟩
    intro a ha v hv he
    simp only [List.mem_append] at hv
    rcases hv with hv|hv|hv|hv|hv|hv
    · exact (cross0_1 a ha) (by rw [he]; exact hv)
    · exact (cross0_2 a ha) (by rw [he]; exact hv)
    · exact (cross0_3 a ha) (by rw [he]; exact hv)
    · exact (cross0_4 a ha) (by rw [he]; exact hv)
    · exact (cross0_5 a ha) (by rw [he]; exact hv)
    · exact (cross0_6 a ha) (by rw [he]; exact hv)
  exact ndJoin0

theorem concreteRoute1_length : concreteRoute1.length-1=138 := by
  let b0 : List ExpandedVertex := [liftIV 115,liftIV 114,liftIV 113,liftIV 112,liftIV 111,liftIV 110,liftIV 109,liftIV 108,liftIV 107,liftIV 106,liftIV 105,liftIV 104,liftIV 103,liftIV 102,liftIV 101,liftIV 100,liftIV 99,liftIV 98,liftCV 9,liftIV 21]
  let b1 : List ExpandedVertex := [liftIV 20,liftIV 19,liftIV 18,liftIV 17,liftIV 16,liftIV 15,liftIV 14,liftIV 13,liftCV 1,liftIV 2,liftIV 1,liftIV 0,liftCV 0,liftIV 3,liftIV 4,liftIV 5,liftIV 6,liftIV 7,liftIV 8,liftIV 9]
  let b2 : List ExpandedVertex := [liftIV 10,liftIV 11,liftIV 12,liftCV 8,liftCV 5,liftIV 47,liftIV 48,liftIV 49,liftIV 50,liftIV 51,liftIV 52,liftIV 53,liftIV 54,liftIV 55,liftIV 56,liftIV 57,liftCV 7,liftCV 6,liftIV 58,liftIV 59]
  let b3 : List ExpandedVertex := [liftIV 60,liftIV 61,liftIV 62,liftIV 63,liftIV 64,liftIV 65,liftIV 66,liftCV 15,liftIV 91,liftCV 17,liftIV 73,liftIV 72,liftIV 71,liftIV 70,liftIV 69,liftCV 13,liftIV 46,liftIV 45,liftIV 44,liftIV 43]
  let b4 : List ExpandedVertex := [liftIV 42,liftCV 4,liftCV 10,liftIV 32,liftIV 31,liftIV 30,liftIV 29,liftIV 28,liftIV 27,liftIV 26,liftIV 25,liftIV 24,liftCV 2,liftIV 22,liftIV 23,liftCV 3,liftIV 33,liftIV 34,liftIV 35,liftIV 36]
  let b5 : List ExpandedVertex := [liftIV 37,liftIV 38,liftIV 39,liftIV 40,liftIV 41,liftCV 12,liftCV 11,liftIV 116,liftIV 117,liftIV 118,liftIV 119,liftIV 120,liftIV 121,liftIV 122,liftIV 123,liftIV 124,liftIV 125,liftIV 126,liftIV 127,liftIV 128]
  let b6 : List ExpandedVertex := [liftIV 129,liftIV 130,liftIV 131,liftIV 132,liftIV 133,liftIV 134,liftIV 135,liftIV 136,liftIV 137,liftIV 138,liftIV 139,liftIV 140,liftIV 141,liftIV 142,liftIV 143,liftIV 144,liftIV 145,liftIV 146,liftIV 147]
  change (b0++(b1++(b2++(b3++(b4++(b5++b6)))))).length-1=138
  simp only [List.length_append]
  have hl0 : b0.length=20 := by rfl
  have hl1 : b1.length=20 := by rfl
  have hl2 : b2.length=20 := by rfl
  have hl3 : b3.length=20 := by rfl
  have hl4 : b4.length=20 := by rfl
  have hl5 : b5.length=20 := by rfl
  have hl6 : b6.length=19 := by rfl
  omega

theorem concreteRoute1_projection : projectCore concreteRoute1 = [9,1,0,8,5,7,6,15,17,13,4,10,2,3,12,11] := by decide

theorem concreteRoute1_omits : ∀ v∈omissionGroup 0, v∉concreteRoute1 := by
  letI : DecidablePred (fun v : ExpandedVertex => v∉concreteRoute1) := fun v => by infer_instance
  letI : Decidable (∀ v∈omissionGroup 0, v∉concreteRoute1) := List.decidableBAll _ _
  decide

end OPL181
