-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap

open D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap (seidel result sharp)
open D5.S3.Combinatorics.SpectralGraph.MandalMannaDQDilworthRefutation (cGraph reverseCGraph)
open scoped Classical

/-- The two recursive graph constructions agree under the blockwise vertex identification. -/
private theorem seidelGapGraphIso (rev : List ℕ) :
    Nonempty (seidelGapReverseCGraph rev ≃g reverseCGraph rev) := by
  induction rev with
  | nil =>
    change Nonempty ((⊥ : SimpleGraph PEmpty) ≃g (⊥ : SimpleGraph PEmpty))
    exact ⟨SimpleGraph.Iso.refl⟩
  | cons a rest ih =>
    obtain ⟨iso⟩ := ih
    let joined := iso.sumCongr (SimpleGraph.Iso.refl (G := (⊤ : SimpleGraph (Fin a))))
    change Nonempty
      (((seidelGapReverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ ≃g
        ((reverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ)
    refine ⟨{ toEquiv := joined.toEquiv, map_rel_iff' := ?_ }⟩
    intro u v
    simp only [SimpleGraph.compl_adj]
    exact and_congr (not_congr joined.toEquiv.apply_eq_iff_eq) (not_congr joined.map_adj_iff)

private theorem seidelGapSpectrum (α : List ℕ) :
    spectrum ℝ (seidelGapMatrix (seidelGapCGraph α)) =
      spectrum ℝ (seidel (cGraph α)) := by
  obtain ⟨iso⟩ := seidelGapGraphIso α.reverse
  let reindex := Matrix.reindexAlgEquiv ℝ ℝ iso.toEquiv
  have hreindex :
      reindex (seidelGapMatrix (seidelGapCGraph α)) = seidel (cGraph α) := by
    ext i j
    have adj : (seidelGapCGraph α).Adj (iso.toEquiv.symm i) (iso.toEquiv.symm j) ↔
        (cGraph α).Adj i j := iso.symm.map_adj_iff
    change seidelGapMatrix (seidelGapCGraph α) (iso.toEquiv.symm i) (iso.toEquiv.symm j) =
      seidel (cGraph α) i j
    simp only [seidelGapMatrix, seidel, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.smul_apply, SimpleGraph.adjMatrix_apply, Equiv.apply_eq_iff_eq, adj]
    split_ifs <;> rfl
  rw [← hreindex]
  exact (AlgEquiv.spectrum_eq reindex _).symm

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro α hα hn
    rw [seidelGapSpectrum]
    exact result α hα hn
  · intro ε hε
    obtain ⟨k, hk, μ, hlo, hhi, hpos, hneg⟩ := sharp ε hε
    refine ⟨k, hk, μ, hlo, hhi, ?_, ?_⟩
    · rw [seidelGapSpectrum]
      exact hpos
    · rw [seidelGapSpectrum]
      exact hneg
