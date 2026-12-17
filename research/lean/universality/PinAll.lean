import PinScheme

/-!
# All remainders can be embedded after conditioning on the template sample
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

theorem forced_loss (hx : ¬(Δ+1) ∣ n) (G : Host n) (A : Host n) :
    bad Δ (G ∪ A) ≤ ∑ m ∈ (range (n+1)).filter (possible n (Δ+1)),
       lossAt G (Δ+1) Δ (rho (Δ+1)) m A := by
  have nn (m : ℕ) : 0 ≤ lossAt G (Δ+1) Δ (rho (Δ+1)) m A := mark_nonneg _
  by_cases hh : AllDegree (G ∪ A) Δ
  · simpa only [bad,mark,not_true_eq_false,hh,if_false] using (show
      0 ≤ ∑ m ∈ (range (n+1)).filter (possible n (Δ+1)),
        lossAt G (Δ+1) Δ (rho (Δ+1)) m A from sum_nonneg (fun i _ => nn i))
  have h : ¬∀ m, possible n (Δ+1) m → Fills G A (Δ+1) Δ (rho (Δ+1)) m :=
    fun h => hh (finish_graph hx h)
  push Not at h
  obtain ⟨m,hm,h'⟩ := h
  have hu : m ∈ (range (n+1)).filter (possible n (Δ+1)) := by
    obtain ⟨t,ht⟩ := hm.2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩
  refine le_trans ?_ (single_le_sum (fun i _ => nn i) hu)
  simp [bad,lossAt,hh,h']

theorem after_sample (hp : Scheme n k K L (Δ+1) Δ D b (rho (Δ+1)) α η x y)
    (ha : source G (Δ+1) v k) (hx : ¬(Δ+1) ∣ n)
    (hs : ∀ s ∈ range n, supply G (Δ+1) v K L s (factor y n) (strength (rho (Δ+1)) y n) G₀) :
    (coin (pairs n) (rate n (α+η)) (fun A => bad Δ (G ∪ (G₀ ∪ A)))) ≤ slack n := by
  let R := (range (n+1)).filter (possible n (Δ+1))
  let f := fun m A => lossAt G (Δ+1) Δ (rho (Δ+1)) m (G₀ ∪ A)
  have hn := Nat.zero_lt_of_lt v.isLt
  refine (coin_mono (rate_pos hn _).le hp.prob (fun A _ => forced_loss hx G (G₀ ∪ A))).trans ?_
  rw [coin_sum R _ _ f]
  refine (sum_le_sum (g:=fun _ => room (Universality.scale n))
    (fun _ hm => per_order hp ha hx hs (mem_filter.mp hm).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,slack]
  apply mul_le_mul_of_nonneg_right _ (room_pos _).le
  exact_mod_cast (show R.card ≤ n+1 from (card_filter_le ..).trans_eq (card_range _))

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
