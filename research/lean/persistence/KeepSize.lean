import KeepFinite
import KeepMinimum

/-!
# A ground-set bound and a sharp local example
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

theorem available_size (hy : Legal H Y) (hu : u ∈ Y) (hs : Y ⊆ W) (hn : W.card ≤ n+1) :
    (available H W Y u).card ≤ n := by
  have hh : available H W Y u ⊆ W.erase u := by
    intro v hv
    obtain ⟨hv,hn⟩ := mem_filter.mp (mem_filter.mp hv).1
    refine mem_erase.mpr ⟨?_,hv⟩
    rintro rfl
    exact hn (by rwa [insert_eq_of_mem hu])
  have he := card_le_card hh
  rw [card_erase_of_mem (hs hu)] at he
  omega

theorem finite_upper (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v)
    (hs : W.card ≤ n+1) (ht' : charge (fun v => z v * p v) W ≤ t) (ht : 0 < t) (hn : 2 ≤ n) :
    gap H W z p w ≤ finiteRatio n t * cubic H W z p w := by
  apply local_upper hb hz hp hw _ ht hn
  intro Y hy hY u hu
  refine ⟨available_size hY hu hy hs,le_trans ?_ ht'⟩
  exact sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans (filter_subset ..))
    fun v _ _ => mul_nonneg (hz v) (hp v).1

theorem uniform_limit (H : Graph V) (hs : W.card ≤ n+1) (ht : 0 < t) (hn : 2 ≤ n)
    (hd : 0 < d) : localLimit H W (fun _ => t/n/d*d) n t := by
  intro Y hy hY u hu
  have hh := available_size hY hu hy hs
  refine ⟨hh,?_⟩
  have hn' : 0 < n := by omega
  simp only [charge,div_mul_cancel₀ _ hd.ne',sum_const,nsmul_eq_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh :
    ((available H W Y u).card:ℝ) ≤ n) (show 0 ≤ t/n by positivity))
    (mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).le

theorem at_limit (hu : u ∉ S) (ht : 0 < t) (hn : 2 ≤ S.card) (hd : 0 < d) (hd' : d ≤ 1) :
    gap (spokes u S) (insert u S) (fun _ => t/S.card/d) (fun _ => d) (fun _ => 1) /
    cubic (spokes u S) (insert u S) (fun _ => t/S.card/d) (fun _ => d) (fun _ => 1)
      = finiteRatio S.card t := by
  have hs : 0 < S.card := by omega
  have hx : 0 < t/S.card := by positivity
  rw [star_gap hu hx.le hd hd',star_cubic hu _ hd,mul_div_mul_left _ _ hx.ne',finiteRatio,model]

end
end Flagship.Containers.Routing.Persistence
