import WalkPrices

/-!
# A common reciprocal price over all base hypergraphs
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
/-- The same price factor must work at every base price at least one.
The base graph has rank at most r and can have arbitrarily many vertices. -/
def good (m r : ℕ) (x : ℝ) : Prop :=
  ∀ (U : Type) [DecidableEq U] [Fintype U] (J : Graph U), ranked J univ r →
    ∀ q : ℝ, 1 ≤ q → τ q J ≤ mean m J (q/x)

def admissible (m r : ℕ) : Set ℝ := {x | x = 0 ∨ 0 < x ∧ good m r x}

def threshold (m r : ℕ) := sSup (admissible m r)

theorem test (hr : 0 < r) {x : ℝ} (hx : x ∈ admissible m r) :
    x ∈ affordable m r := by
  rcases hx with hx|⟨hx,h⟩
  · exact Or.inl hx
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  refine Or.inr ⟨hx,?_⟩
  have hp := h (Fin r) {univ} (by simp [ranked]) 1 le_rfl
  rwa [base_value] at hp

theorem below (hm : 0 < m) (hr : 0 < r) :
    threshold m r ≤ capacity m r := by
  refine csSup_le ⟨0,Or.inl rfl⟩ fun x hx =>
    le_csSup ⟨relaxed m r 1,upper hm hr (by norm_num)⟩ (test hr hx)

theorem lift (hm : 0 < m) (hr : 1 < r) (hx : 0 < x) (hl : x ≤ normal m r) :
    good m r x := by
  intro U _ _ J h q hq
  have hy : 0 < q/x := div_pos (zero_lt_one.trans_le hq) hx
  refine restoring h hm hr hq hy ?_
  exact (div_mul_cancel₀ q hx.ne').symm.le.trans (mul_le_mul_of_nonneg_left hl hy.le)

theorem bound (hm : 0 < m) (hr : 1 < r) : normal m r ≤ threshold m r := by
  have hp : 0 < r := by omega
  refine le_csSup_of_le (b := max (normal m r) 0)
    ⟨relaxed m r 1,fun x hx => upper hm hp (by norm_num) x (test hp hx)⟩ ?_ (le_max_left _ _)
  rcases le_or_gt (normal m r) 0 with h|h
  · exact Or.inl (max_eq_right h)
  rw [max_eq_left h.le]
  exact Or.inr ⟨h,lift hm hr h le_rfl⟩

def ratio (m r : ℕ) := ((m:ℝ) - 2*threshold m r) / (√m * width r)

theorem squeeze (hm : 0 < m) (hr : 1 < r) :
    correction m r ≤ ratio m r ∧ ratio m r ≤ 1 + 1/(width r)^2 := by
  have hw := width_pos hr
  have hd : 0 < √(m:ℝ)*width r := by positivity
  have h₁ := below hm (show 0 < r by omega)
  have h₂ := bound hm hr
  unfold normal at h₂
  exact ⟨div_le_div_of_nonneg_right (by linarith only [h₁]) hd.le,
    (div_le_iff₀ hd).mpr (by linarith only [h₂])⟩

end
end Flagship.Containers.Routing.Half.Walk
