/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter Topology

namespace Erdos1045

/-- $\Delta(z_1, \ldots, z_n) = \prod_{i \ne j} \lvert z_i - z_j\rvert$, over ordered pairs. -/
noncomputable def Δ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖

/-- The maximum of $\Delta$ over $z_1, \ldots, z_n$ with $\lvert z_i - z_j\rvert \le 2$. -/
noncomputable def M (n : ℕ) : ℝ :=
  sSup {d | ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = d}

/-- Pommerenke [Po61]: $\Delta \le 2^{O(n)} n^n$. -/
theorem erdos_1045.variants.pommerenke :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → M n ≤ C ^ n * (n : ℝ) ^ n := by
  sorry

end Erdos1045
