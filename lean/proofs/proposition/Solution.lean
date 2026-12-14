import Target
import OAI.Combinatorics.ProgressionColoring.CyclicWitness
import OAI.Combinatorics.ProgressionColoring.UniformTransfer

-- Reused proof from OpenAI under the Apache License 2.0 in the repository.
-- https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/ProgressionColoring
-- The affine field was renamed and several comments were reworded.
-- The Omega tactic comes through Mathlib.Tactic.Order.

open OAI.QuantitativeVanDerWaerden

theorem wishpool_solution : wishpool_target_prop := by
  change Filter.Tendsto (fun k : ℕ => (W 2 k : ℝ) ^ (1 / (k : ℝ))) Filter.atTop Filter.atTop
  exact kthRoot_tendsto_of_cyclicLowerBound (c := 1 / 100000) (by norm_num)
    exists_cyclic_coloring (r := 2) (by omega)
