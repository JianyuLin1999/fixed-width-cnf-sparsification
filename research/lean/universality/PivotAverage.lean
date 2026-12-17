import PivotMean

/-!
# Averaging over all tests before conditioning on availability
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


theorem average_bill (hn : 0 < n) (hm : 0 < m) (hs : s ≤ m) (hd : 0 < D)
    (he : 2 ≤ (D:ℝ)*η) (hr : 0 < ρ) (hk : 1/ρ = α+4*η)
    (hu : u ≤ 1) (hx : overhead Δ * rate n η ≤ u)
    (hl : Valid L) (ho : ∀ C ∈ L, One C ρ) :
    (∑ U ∈ layer n s, total m Δ (trial D U L)) ≤
       (layer n s).card * u * Routing.bill (rate n (α+2*η)) L := by
  unfold total trial Routing.bill Fragments.price
  simp only [sum_filter,prod_const]
  rw [sum_comm, Finset.mul_sum]
  refine sum_le_sum fun C hc => ?_
  exact mean_price hn hm hs hd he hr hk hu hx (hl C hc).1 (hl C hc).2 (ho _ hc)

theorem low_sample (hs : s ≤ n) (ha : abundant G d s) (hu : 0 ≤ u)
    (hh : (∑ U ∈ layer n s, total m Δ (trial D U L)) ≤
       (layer n s).card * (u/2) * m) :
    ∃ U, available G d U ∧ U.card = s ∧ total m Δ (trial D U L) ≤ u * m := by
  let R := (layer n s).filter (available G d)
  have hR : R.Nonempty := by
    obtain ⟨U,hU,hc⟩ := abundant_some hs ha
    exact ⟨U,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hU⟩⟩
  have hb : (∑ U ∈ R, total m Δ (trial D U L)) ≤ ∑ _ ∈ R, u * m := by
    refine le_trans (b:=∑ U ∈ layer n s, total m Δ (trial D U L))
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        fun _ _ _ => sum_nonneg (fun _ _ => price_nn ..)) (hh.trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have ht : ((layer n s).card : ℝ)/2 ≤ R.card := by
      unfold R
      linarith [abundant_le ha,Nat.cast_nonneg (α:=ℝ) (layer n s).card]
    linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ u*m)]
  obtain ⟨U,hU,hU'⟩ := exists_le_of_sum_le hR hb
  exact ⟨U,(mem_filter.mp hU).2,(mem_powersetCard.mp (mem_filter.mp hU).1).2,hU'⟩

end
end Flagship.Containers.Routing.Universality.Pivot
