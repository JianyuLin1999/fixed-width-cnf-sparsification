import KeepRatios

/-!
# Two edges attain the minimum even with fixed positive total weight
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem two_mem {E F : Finset ℕ} {u : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hd : 0 < d) (hd' : d ≤ 1) (he : E.card = k+1) (hf : F.card = k+1) (hi : E ∩ F = {u}) :
    discount d k ^ 2 ∈ ratios k d t := by
  obtain ⟨hl,hh⟩ := overlap hk he hf hi
  have hb : Based {E,F} (E ∪ F) := by
    intro A ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨card_pos.mp (by omega),subset_union_left⟩
    exact ⟨card_pos.mp (by omega),subset_union_right⟩
  have hr : ∀ A ∈ ({E,F} : Graph ℕ), A.card = k+1 := by simp [he,hf]
  have hm : ¬matroidal {E,F} (E ∪ F) := fun h => (matroid_no_fork hb).mp h hh
  have hn : 0 < ((E ∪ F).card:ℝ) := by
    have := card_le_card (show E ⊆ E ∪ F from subset_union_left)
    exact_mod_cast (show 0 < (E ∪ F).card by omega)
  let z : ℕ → ℝ := fun _ => t / (E ∪ F).card / d
  have hz (v : ℕ) : 0 < z v := by unfold z; positivity
  have hc := lt_of_le_of_ne' (cubic_nn {E,F} (E ∪ F) (fun v => (hz v).le)
    (fun _ => hd.le) (fun _ => zero_le_one)) (mt (cubic_zero hb hz (fun _ => hd)
      (fun _ => zero_lt_one)).mp hm)
  refine ⟨_,_,z,fun _ => d,fun _ => 1,hb,fun A ha => (hr A ha).le,fun v => (hz v).le,
    fun _ => ⟨hd.le,hd'⟩,fun _ => le_rfl,fun _ => zero_le_one,?_,hc,?_⟩
  · simp only [z,charge,div_mul_cancel₀ _ hd.ne',sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  rw [exact_lower hb card_le_two hl hr hd,mul_div_cancel_right₀ _ hc.ne']

theorem minimum (hk : 0 < k) (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) :
    IsLeast (ratios k d t) (discount d k ^ 2) := by
  refine ⟨two_mem (E:=range (k+1)) (F:=insert 0 (Ioc k (2*k))) (u:=0)
    hk ht hd hd' (card_range _) ?_ ?_,fun _ h => (endpoints ht hd hd' h).1⟩
  · rw [card_insert_of_notMem (by simp),Nat.card_Ioc]
    omega
  ext v
  simp only [mem_inter,mem_insert,mem_singleton,mem_range,mem_Ioc]
  omega

end
end Flagship.Containers.Routing.Persistence
