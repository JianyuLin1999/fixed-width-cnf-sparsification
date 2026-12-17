import SparseAvoid

/-!
# Building an alphabet whose letters hit every large set
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
open Typical.Boxes
variable {X Y I : Type} [Fintype X] [Fintype I]

structure Regular (Y : Alphabet h M) (N a : ℕ) (ρ : ℝ) : Prop where
  size : ∀ i, (Y i).card ≤ N
  point : ∀ v, freq Y (v ∈ ·) ≤ a
  pair : ∀ v w, v ≠ w → freq Y (fun E => v ∈ E ∧ w ∈ E) ≤ N
  hits : ∀ A : Finset (Fin h), ρ*h ≤ (A.card:ℝ) → freq Y (Disjoint A) ≤ 4*h

def failure (h N a : ℕ) : ℝ :=
  h * Real.exp (-(a:ℝ)/2) + (h:ℝ)^2 * Real.exp (-(N:ℝ)/2) +
    2^h * Real.exp (-(4*(h:ℝ))/2)

theorem sparse_design (hh : 0 < h) (h₁ : 4*M*((N:ℝ)/h) ≤ (a:ℝ))
    (h₂ : 4*M*((N:ℝ)/h)^2 ≤ (N:ℝ)) (h₃ : 4*M*Real.exp (-ρ*N) ≤ 4*(h:ℝ))
    (he : failure h N a < 1) : ∃ Y : Alphabet h M, Regular Y N a ρ := by
  let _ : NeZero h := ⟨hh.ne'⟩
  let μ := (draw N h).iid (Fin M)
  let pt (i : Fin h) (w : Fin M → Row N h) := a < freq w (fun z => i ∈ rowset z)
  let pr (ij : Fin h × Fin h) (w : Fin M → Row N h) :=
    ij.1 ≠ ij.2 ∧ N < freq w (fun z => ij.1 ∈ rowset z ∧ ij.2 ∈ rowset z)
  let ms (A : Finset (Fin h)) (w : Fin M → Row N h) :=
    ρ*h ≤ (A.card:ℝ) ∧ 4*h < freq w (fun z => Disjoint A (rowset z))
  have hp : ∀ i, μ.E (fun w => flag (pt i w)) ≤ Real.exp (-(a:ℝ)/2) := by
    intro i
    exact freq_bound _ _ ((mul_le_mul_of_nonneg_left (touch i) (by positivity)).trans h₁)
  have hq : ∀ ij, μ.E (fun w => flag (pr ij w)) ≤ Real.exp (-(N:ℝ)/2) := by
    rintro ⟨i,j⟩
    by_cases hij : i ≠ j
    · simp [pr,hij]
      exact freq_bound _ _ ((mul_le_mul_of_nonneg_left (two_points hij) (by positivity)).trans h₂)
    exact μ.le (fun w => by simp [pr,hij]; positivity)
  have hr : ∀ A, μ.E (fun w => flag (ms A w)) ≤ Real.exp (-(4*(h:ℝ))/2) := by
    intro A
    by_cases hA : ρ*h ≤ (A.card:ℝ)
    · simp only [ms,hA,true_and]
      have hb : 4*M*(draw N h).E (fun z => flag (Disjoint A (rowset z))) ≤ ((4*h:ℕ):ℝ) := by
        push_cast
        exact (mul_le_mul_of_nonneg_left (avoid hA) (by positivity)).trans h₃
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using freq_bound (draw N h)
        (fun z => Disjoint A (rowset z)) hb
    exact μ.le (fun w => by simp [ms,hA]; positivity)
  let total := fun w => flag (∃ i ∈ univ, pt i w) + flag (∃ ij ∈ univ, pr ij w) +
    flag (∃ A ∈ univ, ms A w)
  obtain ⟨w,hw⟩ := μ.find_small total
  have hb : μ.E total ≤ failure h N a := by
    unfold total
    rw [μ.plus,μ.plus]
    have hx := add_le_add (add_le_add (flag_exists μ univ pt (fun i _ => hp i))
      (flag_exists μ univ pr (fun ij _ => hq ij))) (flag_exists μ univ ms (fun A _ => hr A))
    simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,failure,sq] using hx
  have hl := lt_of_le_of_lt (hw.trans hb) he
  unfold total at hl
  have aux (P Q R : Prop) (h : flag P + flag Q + flag R < 1) : ¬P ∧ ¬Q ∧ ¬R := by
    unfold flag at h
    split at h <;> split at h <;> split at h <;> norm_num at h
    all_goals tauto
  obtain ⟨h₄,h₅,h₆⟩ := aux _ _ _ hl
  exact ⟨fun i => rowset (w i),fun _ => row_size _,
    fun v => le_of_not_gt (fun h => h₄ ⟨v,mem_univ _,h⟩),
    fun i j hne => le_of_not_gt (fun h => h₅ ⟨(i,j),mem_univ _,hne,h⟩),
    fun A hA => le_of_not_gt (fun h => h₆ ⟨A,mem_univ _,hA,h⟩)⟩

end
end Flagship.Binary
