import PivotStock

/-!
# The finite conditional union bound for all bounded-degree targets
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


def bad (Δ : ℕ) (H : Host n) := mark (¬AllDegree H Δ)
def slack (n : ℕ) := ((n:ℝ)+1) * room (Universality.scale n)

theorem bad_anti (n Δ : ℕ) : Antitone (bad (n:=n) Δ) := by
  intro G H hs
  refine mark_order (mt (fun h => ?_))
  intro F hf hd
  obtain ⟨σ,hσ⟩ := h _ hf hd
  exact ⟨σ,hσ.trans hs⟩

theorem mark_upper (A : Prop) : mark A ≤ 1 := by
  unfold mark
  split <;> norm_num

theorem fail_imp (ha : abundant G (Δ+1) (n%(Δ+1))) (A : Host n) :
    bad Δ (G ∪ A) ≤ ∑ m ∈ (range (n+1)).filter (possible n (Δ+1)),
       lossAt G (Δ+1) Δ (rho (Δ+1)) m A := by
  have nn (m : ℕ) : 0 ≤ lossAt G (Δ+1) Δ (rho (Δ+1)) m A := mark_nonneg _
  by_cases hh : AllDegree (G ∪ A) Δ
  · simpa only [bad,mark,not_true_eq_false,hh,if_false] using (show
      0 ≤ ∑ m ∈ (range (n+1)).filter (possible n (Δ+1)),
        lossAt G (Δ+1) Δ (rho (Δ+1)) m A from sum_nonneg (fun i _ => nn i))
  have h : ¬∀ m, possible n (Δ+1) m → Fills G A (Δ+1) Δ (rho (Δ+1)) m :=
    fun h => hh (combine ha h)
  push Not at h
  obtain ⟨m,hm,h'⟩ := h
  have hu : m ∈ (range (n+1)).filter (possible n (Δ+1)) := by
    obtain ⟨t,ht⟩ := hm.2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩
  refine le_trans ?_ (single_le_sum (fun i _ => nn i) hu)
  simp [bad,lossAt,hh,h']

theorem conditional_failure (hn : 0 < n) (hp : Plan n (Δ+1) Δ D b (rho (Δ+1)) α η a)
    (hg : stocked G (Δ+1) b a) :
    coin (pairs n) (rate n (α+η)) (fun A => bad Δ (G ∪ A)) ≤ slack n := by
  let L := (range (n+1)).filter (possible n (Δ+1))
  let f := lossAt G (Δ+1) Δ (rho (Δ+1))
  have ha := hg _ (grid_base hp.base b)
  refine (coin_mono (rate_pos hn _).le hp.prob (fun A _ => fail_imp ha A)).trans ?_
  rw [coin_sum L _ _ f]
  refine (sum_le_sum (g:=fun _ => room (Universality.scale n))
    (fun _ hm => per_size hp hg (mem_filter.mp hm).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,slack]
  apply mul_le_mul_of_nonneg_right _ (room_pos _).le
  exact_mod_cast (show L.card ≤ n+1 from (card_filter_le ..).trans_eq (card_range _))

end
end Flagship.Containers.Routing.Universality.Pivot
