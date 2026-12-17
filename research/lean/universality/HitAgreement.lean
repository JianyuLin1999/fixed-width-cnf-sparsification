import HitFull

/-!
# Agreement of the two increasing events at every step of a divisible process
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

theorem divisible_needed (hd : Δ+1 ∣ m) (hu : UniversalOn G m Δ) :
    isolatedCount Δ G ≤ n-m := by
  obtain ⟨S,T,hs,ht,_,hu⟩ := fillTest_copy hu
  have he := card_le_card hu
  rw [ht,Nat.mod_eq_zero_of_dvd hd] at he
  have hx := card_le_card (sdiff_subset_sdiff (subset_univ (unhit Δ G)) (Subset.refl S))
  rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin,hs] at hx
  rw [isolatedCount,←card_sdiff_add_card_inter _ S]
  omega

def agree (Δ : ℕ) (R : Finset (Host n)) :=
  ∀ G ∈ R, AllDegree G Δ ↔ isolatedCount Δ G ≤ 0

theorem agree_iff (hd : Δ+1 ∣ n) (R : Finset (Host n)) :
    agree Δ R ↔ ¬late Δ R := by
  constructor
  · rintro h ⟨G,hg,hc,hu⟩
    exact hu ((h G hg).mpr hc)
  intro h G hg
  exact ⟨fun hu => by simpa using divisible_needed hd (on_self hu),
    fun hc => by by_contra he; exact h ⟨G,hg,hc,he⟩⟩

def agreeRate (n Δ : ℕ) := mean (pairs n) fun R => mark (agree Δ R)

theorem agreement (hd : Δ+1 ∣ n) :
    agreeRate n Δ = 1 - lateRate n Δ := by
  rw [eq_sub_iff_add_eq,agreeRate,lateRate,←mean_add,←mean_const (pairs n) 1]
  exact mean_eq fun R _ => by by_cases hh : late Δ R <;> simp [agree_iff hd,mark,hh]

/-- At orders divisible by Δ+1, with high probability the two properties agree
on the entire random graph process, including their first occurrence. -/
theorem divisible_process (hΔ : 2 ≤ Δ) (hi : HKMP Δ) :
    Tendsto (fun m : ℕ => agreeRate (m*(Δ+1)) Δ) atTop (𝓝 1) := by
  have hm : Tendsto (fun m : ℕ => m*(Δ+1)) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m (Nat.succ_pos Δ)) tendsto_id
  have hl := tendsto_const_nhds (x:=(1:ℝ)) |>.sub ((from_coverage hΔ hi).comp hm)
  rw [sub_zero] at hl
  exact hl.congr' (Eventually.of_forall fun m => (agreement (dvd_mul_left (Δ+1) m)).symm)

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
