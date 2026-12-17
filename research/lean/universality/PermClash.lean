import PermCharge

/-!
# Total charge of intersecting prescriptions
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {ι V : Type*} [Fintype V] [DecidableEq V] {W S T : Finset V} {f g : V → Fin m} {v : V}
variable {O : Finset (V → Fin m)} {A : ι → Finset V} {Y : ι → V → Fin m} {I J : Finset ι}

theorem overlap_sum {α : Type*} [DecidableEq α] {B : ι → Finset α} {X : ι → ℝ} {c : ℝ}
    (h : ∀ v, ∑ j ∈ I, (if v ∈ B j then X j else 0) ≤ c)
    (hx : ∀ j, 0 ≤ X j) (S : Finset α) :
    ∑ j ∈ I, (if Disjoint S (B j) then 0 else X j) ≤ S.card * c := by
  calc
    _ ≤ ∑ j ∈ I, ∑ v ∈ S, if v ∈ B j then X j else 0 := by
      apply sum_le_sum
      intro j _
      split
      · exact sum_nonneg fun _ _ => by split <;> first | exact hx _ | exact le_rfl
      next hn =>
        obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hn
        simpa [hv'] using single_le_sum
          (f:=fun v => if v ∈ B j then X j else 0)
          (fun _ _ => by split <;> first | exact hx _ | exact le_rfl) hv
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_card_nsmul S _ c (fun v _ => h v)

omit [Fintype V] in
theorem clash (h : Light A Y I) (hs : J ⊆ I) (i : ι) :
    ∑ j ∈ J \ J.filter (away A Y i), charge A m j ≤ (A i).card/4 := by
  have hs' : J \ J.filter (away A Y i) ⊆ I := sdiff_subset.trans hs
  calc
    _ ≤ ∑ j ∈ I, ((if Disjoint (A i) (A j) then 0 else charge A m j) +
        if Disjoint ((A i).image (Y i)) ((A j).image (Y j)) then 0 else charge A m j) := by
      refine le_trans (b:=∑ j ∈ I, if away A Y i j then 0 else charge A m j) ?_ ?_
      · simp_rw [←ite_not (away A Y i _) (charge A m _) (0:ℝ)]
        rw [←sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun j hj => by
          obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
          exact mem_filter.mpr ⟨hs h₁,fun hh => h₂ (mem_filter.mpr ⟨h₁,hh⟩)⟩)
          (fun j _ _ => charge_nn _ _ _)
      refine sum_le_sum fun j _ => ?_
      have h₀ := charge_nn A m j
      unfold away
      split_ifs <;> simp_all only [zero_add,add_zero,le_refl,le_add_iff_nonneg_left] <;> tauto
    _ ≤ _ := by
      rw [sum_add_distrib]
      have hh := add_le_add (overlap_sum h.1 (charge_nn A m) (A i))
        (overlap_sum (B:=fun j => (A j).image (Y j)) h.2 (charge_nn A m) ((A i).image (Y i)))
      have h₀ : (((A i).image (Y i)).card:ℝ) ≤ (A i).card := Nat.cast_le.mpr card_image_le
      linarith

end
end Flagship.Containers.Routing.Universality.Pivot
