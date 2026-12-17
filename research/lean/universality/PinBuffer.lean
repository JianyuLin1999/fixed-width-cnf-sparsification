import PinBan

/-!
# Forbidding all labels near the prescribed target sites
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

def forbidden (J : Host m) (D : ℕ) (A₀ : Finset (Fin m)) (ν : Fin m → Fin r) :=
  (A₀.biUnion (fun x => reach J x (D+D))).image ν

theorem no_near (h : Frame Z e ν ι) (hz : Disjoint T Z)
    (he : ∀ i ∈ exclude T (forbidden J D (Z.image e) ν), ¬fixedAt i.1 i.2 π) :
    far J (T.image (complete Z e ι π)) (Z.image e) D := by
  intro x hx y hy hr
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have hb : π v ∈ forbidden J D (Z.image e) ν := by
    rw [use_free hz hv] at hr
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨y,hy,reach_rev hr⟩,h.cancel _⟩
  refine he (unary v (π v)) (mem_image.mpr ⟨(v,π v),mem_product.mpr ⟨hv,hb⟩,rfl⟩) ?_
  intro x hx
  rw [show x = v from mem_singleton.mp hx]
  rfl

theorem forbidden_size (hj : J ⊆ pairs m) (hd : Deg J Δ) (hz : Z.card ≤ K)
    (D : ℕ) (e : Fin n → Fin m) (ν : Fin m → Fin r) :
    (forbidden J D (Z.image e) ν).card ≤ K * radius Δ D := by
  exact card_image_le.trans ((card_biUnion_le_card_mul _ _ _ (fun x _ => reach_card hj hd x _)).trans
    (Nat.mul_le_mul_right _ (card_image_le.trans hz)))

theorem buffer_cost (hp : Controls n K d Δ D b ρ α η) (ht : b*T.card ≤ 3*r)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (hz : Z.card ≤ K)
    (e : Fin n → Fin m) (ν : Fin m → Fin r) :
    512 * (T.card:ℝ) ≤ r ∧
    (T.Nonempty → 512 * ((forbidden J D (Z.image e) ν).card:ℝ) ≤ r) ∧
    (T.card:ℝ) * breadth Δ D ≤ r / 32 := by
  have h₁ : (b:ℝ) * T.card ≤ 3*r := by exact_mod_cast ht
  have h₂ := mul_le_mul_of_nonneg_right hp.radiusBound (Nat.cast_nonneg (α:=ℝ) T.card)
  have h₃ : (1:ℝ) ≤ radius Δ D := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by unfold radius;positivity) : 1 ≤ radius Δ D)
  have h₄ : (1536:ℝ) ≤ b := by
    refine le_trans ?_ hp.buffer
    nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨by linarith [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) T.card)],?_,
    by linarith⟩
  intro hT
  have hb : (b:ℝ) ≤ 3*r := by
    have h := (Nat.le_mul_of_pos_right b (card_pos.mpr hT)).trans ht
    exact_mod_cast h
  have hc : ((forbidden J D (Z.image e) ν).card:ℝ) ≤ (K:ℝ)*radius Δ D := by
    exact_mod_cast forbidden_size hj hd hz D e ν
  linarith [hp.buffer]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
