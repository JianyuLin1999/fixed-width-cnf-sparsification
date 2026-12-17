import TwinLimit

/-!
# A random ordering outside the distinguished set
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

namespace Twins
variable {π : Equiv.Perm (Fin n)}

variable {σ : Fin m ↪ Fin n}

theorem no_touch (he : univ.map σ = univ \ S) (E : Finset (Fin m)) :
    E.map σ ∉ block S := by
  intro h
  apply (mem_filter.mp h).2
  refine disjoint_left.mpr fun x hx => ?_
  have ht : E.map σ ⊆ univ \ S := he ▸ map_subset_map.mpr (subset_univ E)
  exact (mem_sdiff.mp (ht hx)).2

theorem order_blind (he : univ.map σ = univ \ S) (R : Finset (Host n)) (G : Host n) :
    subrun σ (early (G \ block S) R) = subrun σ (early G R) := by
  have hi (Y : Host n) : inside σ (Y ∩ (G \ block S)) = inside σ (Y ∩ G) := by
    ext E
    simp only [inside,OrderLaw.project,mem_filter,mem_inter,Finset.mem_sdiff,no_touch he,not_false_eq_true,
      and_true]
  have hu (Y : Host n) : inside σ ((G \ block S) ∪ Y) = inside σ (G ∪ Y) := by
    ext E
    simp only [inside,OrderLaw.project,mem_filter,mem_union,Finset.mem_sdiff,no_touch he,not_false_eq_true,
      and_true]
  simp only [subrun,projPath,early,part,image_union,image_image]
  exact congrArg₂ (· ∪ ·)
    (image_congr fun Y _ => hi Y) (image_congr fun Y _ => hu Y)

def outsideCost (σ : Fin m ↪ Fin n) (c : Finset (Host m) → ℝ) (G : Host n) :=
  mean (pairs n) fun R => c (subrun σ (early G R))

theorem outside_blind (he : univ.map σ = univ \ S) (c : Finset (Host m) → ℝ) :
    blind (block S) (outsideCost σ c) := by
  intro G
  unfold outsideCost
  simp_rw [order_blind he]

theorem outside_range (σ : Fin m ↪ Fin n) {c : Finset (Host m) → ℝ}
    (hc : ∀ R, 0 ≤ c R ∧ c R ≤ 1) (G : Host n) :
    0 ≤ outsideCost σ c G ∧ outsideCost σ c G ≤ 1 := by
  constructor
  · rw [←mean_const (pairs n) 0]
    exact mean_order fun _ _ => (hc _).1
  rw [←mean_const (pairs n) 1]
  exact mean_order fun _ _ => (hc _).2

theorem outside_total (σ : Fin m ↪ Fin n) (c : Finset (Host m) → ℝ) (p : ℝ) :
    coin (pairs n) p (outsideCost σ c) = mean (pairs m) c :=
  (coin_early _ _ (fun R => c (subrun σ R))).trans
    (mean_project (Finset.map_injective σ) (respects σ) c)

theorem outside_mark (σ : Fin m ↪ Fin n) (c : Finset (Host m) → ℝ) (p : ℝ)
    (S : Finset (Fin n)) (Δ : ℕ) :
    (coin (pairs n) p fun G => outsideCost σ c G * mark (S ⊆ unhit Δ G)) =
      trial n p fun G R => mark (S ⊆ unhit Δ G) * c (subrun σ R) := by
  unfold trial outsideCost
  simp_rw [mean_mul]
  exact coin_match p fun G _ => mul_comm ..

end Twins

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
