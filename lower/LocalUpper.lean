import OrderCertificates
import Mathlib.Tactic

/-! For every omitted edge there is a certificate involving at most k blocks.
In uniformly random reading order its target is last with probability at least
1/k. A positive fraction of the (order, block) pairs therefore have many
active edges, and one order works on average over all accepted words. -/
namespace Local9.Activation
open Finset Phase3.BlockOptions
open scoped Classical
variable {t : ℕ}

/-- For any certificate the target block is last at least 1/|T| of the time.
A transposition of ranks gives an injection into T times those orders. -/
theorem last_count (i : Fin t) (T : Finset (Fin t)) (hi : i∈T) :
    Fintype.card (Order t) ≤ T.card *
        (univ.filter (fun π : Order t => ∀ j∈T,π j≤π i)).card := by
  classical
  let good := univ.filter (fun π : Order t => ∀ j∈T,π j≤π i)
  let last (π : Order t) := (T.exists_max_image π ⟨i,hi⟩).choose
  have mem (π : Order t) : last π∈T := (T.exists_max_image π ⟨i,hi⟩).choose_spec.1
  let swapped (π : Order t) := (Equiv.swap i (last π)).trans π
  have ing (π : Order t) : swapped π ∈ good := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj
    simp only [swapped,Equiv.trans_apply,Equiv.swap_apply_left]
    apply (T.exists_max_image π ⟨i,hi⟩).choose_spec.2
    by_cases a : j=i
    · simpa only [a,Equiv.swap_apply_left] using mem π
    by_cases b : j=last π
    · simpa only [b,Equiv.swap_apply_right] using hi
    rwa [Equiv.swap_apply_of_ne_of_ne a b]
  let enc (π : Order t) : T × good := (⟨last π,mem π⟩,⟨swapped π,ing π⟩)
  have inj : Function.Injective enc := by
    intro a b eq
    have he : last a = last b := congrArg (fun y : T × good => y.1.val) eq
    have hh : (Equiv.swap i (last a)).trans a=(Equiv.swap i (last b)).trans b :=
      congrArg (fun y : T × good => y.2.val) eq
    rw [←he] at hh
    apply Equiv.ext
    intro x
    simpa only [Equiv.trans_apply,Equiv.swap_apply_self] using
      congrArg (fun z : Order t => z ((Equiv.swap i (last a)) x)) hh
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective enc inj

theorem activation_sum {E : Type*} [DecidableEq E] (eligible : Fin t → Finset E)
    (act : Order t → Fin t → Finset E) (k : ℕ)
    (certificate : ∀ i, ∀ e∈eligible i, ∃ T : Finset (Fin t), i∈T ∧ T.card≤k ∧
      ∀ π : Order t,(∀ j∈T,π j≤π i) → e∈act π i) :
    Fintype.card (Order t) * (∑ i,(eligible i).card) ≤
      k * ∑ π : Order t, ∑ i,(act π i).card := by
  classical
  let o := Fintype.card (Order t)
  have each (i : Fin t) (e : E) (he : e∈eligible i) :
      o ≤ k*(univ.filter fun π : Order t => e∈act π i).card := by
    obtain ⟨T,hi,small,holds⟩ := certificate i e he
    exact (last_count i T hi).trans (Nat.mul_le_mul small (card_le_card (by intro π h; exact mem_filter.mpr ⟨mem_univ _,holds π (mem_filter.mp h).2⟩)))
  have row (i : Fin t) : (eligible i).card*o ≤ k*∑ π : Order t,(act π i).card := by
    calc
      _ = ∑ _ ∈ eligible i,o := by simp
      _ ≤ ∑ e∈eligible i,k*(univ.filter (fun π : Order t => e∈act π i)).card := sum_le_sum (each i)
      _ = k*∑ π : Order t, ((eligible i).filter (fun e => e∈act π i)).card := by
        rw [←mul_sum]; congr 1; simp only [card_eq_sum_ones,sum_filter]; rw [sum_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum (fun π _ => card_le_card
        (show (eligible i).filter (fun e => e∈act π i) ⊆ act π i from fun _ h => (mem_filter.mp h).2)))
  calc
    _ = ∑ i : Fin t,(eligible i).card*o := by rw [←sum_mul,Nat.mul_comm]
    _ ≤ ∑ i : Fin t,k*∑ π : Order t,(act π i).card := sum_le_sum (fun i _ => row i)
    _ = _ := by rw [←mul_sum,sum_comm]

def hot (N price : ℕ) (p : Order t → Fin t → ℕ) (π : Order t) :=
  univ.filter (fun i => N≤price*p π i)

/-- If the total number of eligible edges is at least t*N/L, then at least
1/(2*k*L) of order/block pairs have at least N/(2*k*L) activated edges. -/
theorem hot_orders (p : Order t → Fin t → ℕ) (N k L a : ℕ) (npos : 0<N)
    (cap : ∀ π i,p π i≤N) (many : t*N≤L*a)
    (summed : Fintype.card (Order t)*a ≤ k*∑ π : Order t,∑ i,p π i) :
    Fintype.card (Order t)*t ≤ (2*k*L)*∑ π : Order t,(hot N (2*k*L) p π).card := by
  classical
  let q := 2*k*L
  let o := Fintype.card (Order t)
  have point (π : Order t) (i : Fin t) : q*p π i ≤ N + (if i ∈ hot N q p π then q*N else 0) := by
    by_cases hi : i∈hot N q p π
    · rw [if_pos hi]; exact (Nat.mul_le_mul_left q (cap π i)).trans (Nat.le_add_left _ _)
    · have h : ¬N≤q*p π i := fun a => hi (mem_filter.mpr ⟨mem_univ _,a⟩)
      rw [if_neg hi,Nat.add_zero]; omega
  have row (π : Order t) : q*∑ i,p π i ≤ t*N+(hot N q p π).card*(q*N) := by
    calc
      _ = ∑ i : Fin t,q*p π i := mul_sum ..
      _ ≤ ∑ i : Fin t,(N+(if i∈hot N q p π then q*N else 0)) := sum_le_sum (fun i _ => point π i)
      _ = _ := by simp [sum_add_distrib]
  have upper : q*(∑ π : Order t,∑ i,p π i) ≤ o*(t*N)+(∑ π : Order t,(hot N q p π).card)*(q*N) := by
    rw [mul_sum]; exact (sum_le_sum (fun π _ => row π)).trans_eq (by simp [sum_add_distrib,←sum_mul,o])
  have m := Nat.mul_le_mul_left o many
  have d := Nat.mul_le_mul_left L summed
  have lower : 2*(o*t*N) ≤ q*(∑ π : Order t,∑ i,p π i) := by
    dsimp only [q,o] at *
    nlinarith only [m,d]
  have endp : (o*t)*N ≤ (q*∑ π : Order t,(hot N q p π).card)*N := by
    nlinarith only [lower,upper]
  exact Nat.le_of_mul_le_mul_right endp npos

theorem choose_order {A : Type*} (S : Finset A) (q : ℕ)
    (hs : A → Order t → Finset (Fin t))
    (many : ∀ w∈S,Fintype.card (Order t)*t≤q*∑ π : Order t,(hs w π).card) :
    ∃ π : Order t,S.card*t≤q*∑ w∈S,(hs w π).card := by
  classical
  let o := Fintype.card (Order t)
  obtain ⟨π,_,best⟩ := (univ : Finset (Order t)).exists_max_image
    (fun σ => ∑ w∈S,(hs w σ).card) univ_nonempty
  refine ⟨π,?_⟩
  have h : S.card*(o*t) ≤ q*∑ u : Order t,∑ w∈S,(hs w u).card := by
    calc
      _ = ∑ _∈S,o*t := by simp
      _ ≤ ∑ w∈S,q*∑ u : Order t,(hs w u).card := sum_le_sum many
      _ = _ := by rw [←mul_sum,sum_comm]
  have h' : (∑ u : Order t,∑ w∈S,(hs w u).card)≤o*(∑ w∈S,(hs w π).card) :=
    (sum_le_sum (fun u _ => best u (mem_univ _))).trans_eq (by simp [o])
  have hh := h.trans (Nat.mul_le_mul_left q h')
  have pos : 0<o := Fintype.card_pos
  exact Nat.le_of_mul_le_mul_right (show (S.card*t)*o ≤ (q*∑ w∈S,(hs w π).card)*o by nlinarith only [hh]) pos

end Local9.Activation
