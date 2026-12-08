import Mathlib

open scoped Classical

/-- The vertices of successive disjoint unions, in reverse block order. -/
def seidelGapVertices : List ℕ → Type
  | [] => PEmpty
  | a :: rest => seidelGapVertices rest ⊕ Fin a

instance seidelGapFintype : (rev : List ℕ) → Fintype (seidelGapVertices rev)
  | [] => inferInstanceAs (Fintype PEmpty)
  | a :: rest => by
      change Fintype (seidelGapVertices rest ⊕ Fin a)
      letI := seidelGapFintype rest
      infer_instance

/-- Each step complements the disjoint union of the earlier graph and a clique.
The first step gives an edgeless graph. -/
def seidelGapReverseCGraph : (rev : List ℕ) → SimpleGraph (seidelGapVertices rev)
  | [] => ⊥
  | a :: rest => ((seidelGapReverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ

/-- The C-graph in the chronological order of the positive block sizes. -/
@[reducible] def seidelGapCGraph (α : List ℕ) :
    SimpleGraph (seidelGapVertices α.reverse) :=
  seidelGapReverseCGraph α.reverse

/-- The real Seidel matrix J − I − 2A. -/
noncomputable def seidelGapMatrix {V : Type} (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of (fun _ _ => 1) - 1 - (2 : ℝ) • G.adjMatrix ℝ

def wishpool_target_prop : Prop :=
  (∀ (α : List ℕ), (∀ a ∈ α, 0 < a) → 2 ≤ α.sum →
    spectrum ℝ (seidelGapMatrix (seidelGapCGraph α)) ∩
      Set.Icc (-Real.sqrt 2) (Real.sqrt 2) ⊆ ({-1, 1} : Set ℝ)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 2 ≤ k ∧ ∃ μ : ℝ,
    Real.sqrt 2 < μ ∧ μ < Real.sqrt 2 + ε ∧
    μ ∈ spectrum ℝ (seidelGapMatrix (seidelGapCGraph (List.replicate (2 * k) 1))) ∧
    -μ ∈ spectrum ℝ (seidelGapMatrix (seidelGapCGraph (List.replicate (2 * k) 1))))
