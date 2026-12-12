-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.EdgeLabeling.WildNumber.Result

open D5.S3.Combinatorics.EdgeLabeling.WildNumber.Greedy

private theorem toTargetGreedyRun {n : ℕ} (G : SimpleGraph (Fin n)) (γ : G.edgeSet → Fin 4)
    {W : Finset (Sym2 (Fin n))} (h : IsGreedyRun G γ W) :
    WildNumberGreedyGap.IsGreedyRun G γ W := by
  induction h with
  | empty => exact .empty
  | step _ hstep ih => exact .step ih hstep

private theorem exportGreedyRun {n : ℕ} (G : SimpleGraph (Fin n)) (γ : G.edgeSet → Fin 4)
    {W : Finset (Sym2 (Fin n))} (h : WildNumberGreedyGap.IsGreedyRun G γ W) :
    IsGreedyRun G γ W := by
  induction h with
  | empty => exact .empty
  | step _ hstep ih => exact .step ih hstep

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr
  obtain ⟨n, G, γ, hG, hγ, hwild, ⟨W, hWrun, hWconnected⟩, hsize⟩ :=
    D5.S3.Combinatorics.EdgeLabeling.WildNumber.Result.result r hr
  refine ⟨n, G, γ, hG, hγ, hwild, ⟨W, toTargetGreedyRun G γ hWrun, hWconnected⟩, ?_⟩
  intro U hU
  exact hsize U ⟨exportGreedyRun G γ hU.1, hU.2⟩
