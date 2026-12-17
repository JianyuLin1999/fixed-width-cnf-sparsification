import PolyGrid
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Poly
open Roots Grid Challenge Spectrum
variable {n : ℕ} {K B : Type*} [Field K] [Fintype B] [Nonempty B]

/-- Count the characters killed by the whole direction line, summing also
over the omitted role. -/
theorem line_count (E : Fin (n+1) × B ↪ K) (χ : AddChar (Vec K (n+1)) ℂ)
    (hne : χ ≠ 0) :
    ((univ.filter fun o => ∀ u, χ (shift E o u) = 1).card:ℝ) ≤
      ((n:ℝ) / Fintype.card B) * Fintype.card (Seed n B) := by
  rw [← sum_boole, Fintype.sum_prod_type]
  apply le_trans (b := ∑ _j : Fin (n+1),
    (n:ℝ) * Fintype.card (Fin n → B) / Fintype.card B)
  · apply sum_le_sum
    intro j _
    rw [sum_boole]
    exact annihilation (fun i => col E (j.succAbove i)) χ hne
  · rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    exact le_of_eq (by ring)

variable [Fintype K]

omit [Nonempty B] in
/-- Reindex a full challenge followed by one deletion as a partial row
and an independent unused column. -/
theorem reindex (E : Fin (n+1) × B ↪ K) (T : Finset (Point (n+1) B K) → Prop) :
    ∑ u, ∑ p ∈ draw E u, ind (T ((draw E u).erase p)) =
      (Fintype.card B:ℝ) * ∑ o, ∑ v, ind (T (read E v o)) := by
  have eq (x : Fin (n+1) → B) (v : Vec K (n+1)) :
      ∑ p ∈ draw E (x,v), ind (T ((draw E (x,v)).erase p)) =
      ∑ j, ind (T (read E v (j, fun i => x (j.succAbove i)))) := by
    have hi : Set.InjOn (fun i => cell E v i (x i)) ↑(univ : Finset (Fin (n+1))) :=
      fun _ _ _ _ he => congrArg Prod.fst he
    rw [show draw E (x,v) = univ.image (fun i => cell E v i (x i)) from rfl]
    rw [sum_image hi]
    exact sum_congr rfl (fun j _ => congrArg (fun Y => ind (T Y)) (erase_eq E x v j))
  rw [Fintype.sum_prod_type]
  simp_rw [eq]
  rw [sum_comm, Fintype.sum_prod_type (fun o : Seed n B => ∑ v, ind (T (read E v o)))]
  conv_lhs =>
    arg 2
    ext v
    rw [sum_comm]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm, ← (Fin.insertNthEquiv (fun _ => B) j).sum_comp
    (fun x => ∑ v, ind (T (read E v (j, fun i => x (j.succAbove i))))),
    Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv, Fin.insertNth_apply_succAbove]

theorem total (E : Fin (n+1) × B ↪ K) (T : Finset (Point (n+1) B K) → Prop) :
    ∑ o, ∑ v, ind (T (read E v o)) = deletedDensity (draw E) (n+1) T *
      Fintype.card (Seed n B) * Fintype.card (Vec K (n+1)) := by
  rw [deletedDensity, reindex, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, pow_succ]
  have hB : (0:ℝ) < Fintype.card B := by positivity
  have hK : (0:ℝ) < Fintype.card K := by positivity
  have hV : (0:ℝ) < Fintype.card (Vec K (n+1)) := by positivity
  field_simp

set_option maxHeartbeats 400000 in
theorem variance (E : Fin (n+1) × B ↪ K) (R : Finset (Vec K (n+1)))
    (half : Fintype.card (Vec K (n+1)) = 2 * R.card)
    (hc : Fintype.card B = 2^(n+1)) (T : Finset (Point (n+1) B K) → Prop) :
    let ρ := deletedDensity (draw E) (n+1) T
    ∑ v : R, (hitRate (fun a : R => read E a.val) T v - ρ)^2 ≤
      (2 * ((n+1:ℕ):ℝ) * ρ / (2:ℝ)^(n+1)) * Fintype.card R := by
  intro ρ
  have bound := restricted_variance (shift E) _ (by positivity : 0 ≤ (n:ℝ) / Fintype.card B)
    (line_count E) (fun o v => ind (T (read E v o)))
    (fun o v => by unfold ind; split <;> norm_num)
    (fun o u v => by rw [unchanged_read]) ρ (total E T) R half
  have hr : 0 ≤ ρ := div_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => nonneg _) (by positivity)
  have hR : Fintype.card R = R.card := Fintype.card_coe _
  rw [hR]
  rw [← sum_attach] at bound
  apply bound.trans
  rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (2 * (n:ℝ) * ρ / (2:ℝ)^(n+1)) * R.card := by ring
    _ ≤ _ := by gcongr; omega

end Flagship.Poly
