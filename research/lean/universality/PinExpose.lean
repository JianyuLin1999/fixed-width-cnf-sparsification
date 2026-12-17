import PinLow

/-!
# Removing exceptional boundary images after restricting the allowed placements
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

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

def found (W : Finset (Fin n)) (C : Host n) (o : Fin n) (L : ℕ)
    (G : Host n) (X : Finset (Fin n)) (R : Finset (Fin n → Fin n)) : Prop :=
  ∃ f ∈ R, pushGraph C f ⊆ G ∧ Disjoint ((fringe W C o L).image f) X

variable {o : Fin n}

theorem exposed_selected (hR : R ⊆ places W o U univ) (h : ¬found W C o L G X R) :
    amount (pushGraph C) (R) G ≤
      ∑ r ∈ U, ∑ v ∈ fringe W C o L, ∑ t ∈ X, amount (pushGraph C) (through W o v r t) G := by
  let φ := fun r v t f => mark (f ∈ through W o v r t) * mark (pushGraph C f ⊆ G)
  have hn (r v t f) : 0 ≤ φ r v t f := mul_nonneg (mark_nonneg _) (mark_nonneg _)
  have h₁ (f) (hf : f ∈ R) : mark (pushGraph C f ⊆ G) ≤
      ∑ r ∈ U, ∑ v ∈ fringe W C o L, ∑ t ∈ X, φ r v t f := by
    by_cases hc : pushGraph C f ⊆ G
    · have hh : ¬ Disjoint ((fringe W C o L).image f) X := fun he => h ⟨f,hf,hc,he⟩
      obtain ⟨t,ht,ht'⟩ := not_disjoint_iff.mp hh
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      obtain ⟨hi,hu,_,hd⟩ := (mem_filter.mp (hR hf)).2
      have he : f ∈ through W o v (f o) (f v) := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hi,mem_singleton_self _,fun _ _ _ => mem_univ _,hd⟩,rfl⟩
      refine le_trans ?_ (single_le_sum (fun r _ => sum_nonneg fun u _ =>
        sum_nonneg fun y _ => hn r u y f) hu)
      refine le_trans ?_ (single_le_sum (fun u _ => sum_nonneg fun y _ => hn _ u y f) hv)
      refine le_trans ?_ (single_le_sum (fun y _ => hn _ _ y f) ht')
      simp [φ,he]
    rw [mark_false hc]
    exact sum_nonneg fun r _ => sum_nonneg fun u _ => sum_nonneg fun y _ => hn r u y f
  refine (sum_le_sum h₁).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  have h₂ : ∑ f ∈ R, φ r v t f =
      ∑ f ∈ R with f ∈ through W o v r t, mark (pushGraph C f ⊆ G) := by
    rw [sum_filter]
    exact sum_congr rfl fun f _ => by by_cases h : f ∈ through W o v r t <;> simp [φ,h]
  rw [h₂]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hf => (mem_filter.mp hf).2)
    (fun _ _ _ => mark_nonneg _)

theorem find_of_counts (hR : R ⊆ places W o U univ) (hn : 0 < n) (hp : 0 < p) (ha : 0 < a)
    (hc : 1 ≤ c) (hw : W.card ≤ K) (hx : X.card * a^2 ≤ (n:ℝ))
    (hk : K * overlapCost K l * lowerScale K c ≤ a)
    (h₁ : U.card * rootedMean W C p / lowerScale K c < amount (pushGraph C) (R) G)
    (h₂ : ∀ v ∈ fringe W C o L, ∀ r t, amount (pushGraph C) (through W o v r t) G ≤
      atPair W C p a K l) : found W C o L G X R := by
  by_contra h
  have hl := lowerScale_pos K hc
  have ht := atPair_pos hn hp ha W C K l
  have hn' : 0 < (n:ℝ) := by positivity
  apply not_le.mpr h₁
  refine (exposed_selected hR h).trans ?_
  refine le_trans (sum_le_sum fun r _ => sum_le_sum fun v hv =>
    sum_le_sum fun t _ => h₂ v hv r t) ?_
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₃ : ((fringe W C o L).card:ℝ) ≤ K := by
    exact_mod_cast (card_le_card (show fringe W C o L ⊆ W from sdiff_subset)).trans hw
  refine (mul_le_mul_of_nonneg_right h₃ (mul_nonneg (Nat.cast_nonneg _) ht.le)).trans ?_
  have hm := shapeMass_pos hn hp W C
  unfold atPair rootedMean
  field_simp
  linarith [mul_le_mul_of_nonneg_right hk
    (show 0 ≤ (X.card:ℝ)*a by positivity)]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
