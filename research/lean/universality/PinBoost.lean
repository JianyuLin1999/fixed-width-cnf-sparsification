import PinRaise
import HitBoost

/-!
# A conditional estimate on one extra vertex with no base edges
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

variable {τ : Fin n → Fin n}

variable {σ : Fin m ↪ Fin n}

def cost (m n : ℕ) := slack m + loss n

def Boost (n m Δ k : ℕ) (q : ℝ) :=
  ∀ (σ : Fin m ↪ Fin n) (v : Fin n), univ.map σ = univ \ {v} →
    ∀ J : Host m, almostEvery J (Δ+1) k →
    (coin (pairs n) q fun Q => bad Δ (J.image (Finset.map σ) ∪ Q)) ≤ cost m n

theorem raise_boost (hp : Scheme n k K L (Δ+1) Δ D b (rho (Δ+1)) α η x y)
    (hm : m+1=n) (hx : ¬(Δ+1) ∣ n)
    (hn : 2*K ≤ n) (hs : RootScale n K L 0 (multiplier K) l (factor y n) a)
    (hk : k+t*(Δ+1)=m) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hb : packError m (Δ+1) k w ≤ 1/4)
    (hq : Universality.scale m*w + (strength (rho (Δ+1)) y n + rate n (α+η)) ≤ q)
    (hu : q ≤ 1) : Boost n m Δ k q := by
  intro σ v he J hJ
  let u := strength (rho (Δ+1)) y n + rate n (α+η)
  let z := (Universality.scale m:ℝ)*w
  let G := J.image (Finset.map σ)
  have hz : 0 ≤ z := by unfold z; positivity
  have hn₀ : 0 < n := by omega
  have hu' : 0 < u := add_pos (by unfold strength; positivity) (rate_pos (by omega) _)
  have hz' : z ≤ 1 := (le_add_of_nonneg_right hu'.le).trans (hq.trans hu)
  have hu₀ : u ≤ 1 := (le_add_of_nonneg_left hz).trans (hq.trans hu)
  have h₁ : z+u-z*u ≤ q := (sub_le_self _ (mul_nonneg hz hu'.le)).trans hq
  have h₂ : 0 ≤ z+u-z*u := by linarith [mul_le_mul_of_nonneg_right hz' hu'.le]
  have h₃ : Antitone (fun A => bad Δ (G ∪ A)) :=
    fun _ _ h => bad_anti _ _ (union_subset_union (Subset.refl G) h)
  have h₄ : Antitone (fun R => coin (pairs n) u fun A => bad Δ (G ∪ (R ∪ A))) :=
    fun _ _ h => coin_mono hu'.le hu₀ fun _ _ => h₃ (union_subset_union h (Subset.refl _))
  have hd : 0 < Δ+1 := by omega
  have hl := lift_smaller hJ hd (by omega) hw hw' hb (le_refl z) hz'
  refine (coin_decreasing h₂ h₁ hu h₃ (pairs n)).trans ?_
  rw [←coin_union,cost]
  refine (coin_more hz hz' h₄ (Hit.respects σ)).trans ?_
  rw [coin_push (Finset.map_injective σ)]
  refine le_trans ?_ (add_le_add_left hl _)
  conv_rhs => rhs; rw [←coin_fixed (pairs m) z (loss n)]
  rw [←coin_plus]
  refine coin_mono hz hz' fun R _ => ?_
  by_cases ha : allSmaller (J ∪ R) (Δ+1) k
  · rw [mark_false (not_not.mpr ha),zero_add]
    have hh := raise_source he (Subset.refl ((J ∪ R).image (Finset.map σ))) hm hd hk ha
    have hf := fuse hp hh hx hn hs (le_refl u) hu₀
    rw [image_union] at hf
    simp_rw [←union_assoc]
    exact hf
  rw [mark_true ha]
  refine le_trans (b:=coin (pairs n) u (fun _ => 1))
    (coin_mono hu'.le hu₀ (fun _ _ => mark_upper _)) ?_
  rw [coin_fixed]
  exact le_add_of_nonneg_right (add_nonneg (by positivity) (slack_pos _).le)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
