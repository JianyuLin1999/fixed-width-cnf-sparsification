import TwinOrder

/-!
# Union bound over all possible late exceptional sets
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

def keep (s : ℕ) (S : Finset (Fin n)) : Fin (n-s) ↪ Fin n :=
  if h : (univ \ S).card = n-s then (embed_onto h).choose else Fin.castLEEmb (Nat.sub_le ..)

theorem keep_eq (hs : S.card = s) : univ.map (keep s S) = univ \ S := by
  have h : (univ \ S).card = n-s := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs]
  rw [keep,dif_pos h]
  exact (embed_onto h).choose_spec

def toll (Δ s : ℕ) (c : Finset (Fin n) → Finset (Host (n-s)) → ℝ)
    (G : Host n) (R : Finset (Host n)) :=
  ∑ S ∈ layer n s, mark (S ⊆ unhit Δ G) * c S (subrun (keep s S) R)

theorem toll_nn (Δ : ℕ) {c : Finset (Fin n) → Finset (Host (n-s)) → ℝ}
    (hc : ∀ S R, 0 ≤ c S R) (G : Host n) (R : Finset (Host n)) :
    0 ≤ toll Δ s c G R :=
  sum_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (hc ..)

theorem toll_limit (hΔ : 2 ≤ Δ) (x : ℝ) (s : ℕ)
    (c : ∀ n : ℕ, Finset (Fin n) → Finset (Host (n-s)) → ℝ)
    (hc : ∀ n S R, 0 ≤ c n S R ∧ c n S R ≤ 1)
    (hf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ S ∈ layer n s,
      mean (pairs (n-s)) (c n S) ≤ η) :
    Tendsto (fun n => trial n (window n Δ x) (toll Δ s (c n))) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    filter_upwards [window_bounds hΔ x] with n hp
    refine hy.trans_le ?_
    rw [←coin_fixed (pairs n) (window n Δ x) 0]
    refine coin_mono hp.1 hp.2.2.1 fun B _ => ?_
    rw [←mean_const (pairs n) 0]
    exact mean_order fun _ _ => toll_nn Δ (fun S R => (hc n S R).1) _ _
  intro ε he
  obtain ⟨η,hη,h⟩ := bias hΔ x s (half_pos he)
  filter_upwards [h,hf η hη,eventually_gt_atTop (0:ℕ)] with n hv hm hn
  let p := window n Δ x
  have hb (S : Finset (Fin n)) (hs : S ∈ layer n s) :
      (n:ℝ)^s * (trial n p fun G R =>
        mark (S ⊆ unhit Δ G) * c n S (subrun (keep s S) R)) ≤ ε/2 := by
    have ht := (mem_powersetCard.mp hs).2
    rw [←outside_mark]
    exact hv S ht _ (outside_blind (keep_eq ht) _) (fun G _ => outside_range _ (hc n S) G)
      (by rw [outside_total]; exact hm S hs)
  have hh := sum_le_sum (s:=layer n s) hb
  rw [←mul_sum,←trial_sum p _ (fun S G R =>
    mark (S ⊆ unhit Δ G) * c n S (subrun (keep s S) R)),sum_const,nsmul_eq_mul] at hh
  have hsize : ((layer n s).card:ℝ) ≤ (n:ℝ)^s := by
    simp only [layer,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow n s
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (Nat.cast_nonneg n) s)
  exact hh.trans_lt (mul_lt_mul' hsize (half_lt_self he) (by positivity) (by positivity))

end Twins

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
