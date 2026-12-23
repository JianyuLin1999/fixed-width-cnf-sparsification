import KeepFiniteStrict

/-!
# Attainment of the finite supremum on three vertices and strictness beyond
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

theorem proper_bound (hb : Based H W) (hz : ∀ v, 0 < z v) (hp : Valid p)
    (hp' : ∀ v, 0 < p v) (hw : ∀ v, 0 ≤ w v) (hs : W.card ≤ n+1)
    (ht' : charge (fun v => z v * p v) W = t) (ht : 0 < t) (hn : 3 ≤ n)
    (hc : 0 < cubic H W z p w) :
    gap H W z p w / cubic H W z p w < finiteRatio n t := by
  have hq (v : V) := mul_pos (hz v) (hp' v)
  obtain ⟨a,ha,hat,he⟩ := less_mass ht' ht hq
  apply (div_lt_iff₀ hc).mpr
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (finite_strict hn ha hat) hc)
  apply local_upper hb (fun v => (hz v).le) hp hw _ ha (by omega)
  intro Y hy hY u hu
  refine ⟨available_size hY hu hy hs,le_trans ?_ (he u (hy hu))⟩
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => (hq v).le)
  intro v hv
  obtain ⟨hv,hn⟩ := mem_filter.mp (mem_filter.mp hv).1
  refine mem_erase.mpr ⟨?_,hv⟩
  rintro rfl
  exact hn (by rwa [insert_eq_of_mem hu])

theorem no_max (hn : 3 ≤ n) (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) :
    finiteRatio n t ∉ sized n d t := by
  rintro ⟨H,W,z,hb,_,hs,hz,hT,hc,he⟩
  exact he.not_lt (proper_bound hb hz (fun _ => ⟨hd.le,hd'⟩)
    (fun _ => hd) (fun _ => zero_le_one) hs.le hT ht hn hc)

theorem ratio_two (ht : 0 < t) : finiteRatio 2 t = 1 := by
  rw [finite_ratio_sum (by decide) ht]
  norm_num [sum_range_succ]

theorem maximum_three (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) :
    IsGreatest (sized 2 d t) 1 := by
  have hh := near_star (n:=2) le_rfl hd hd' (half_pos ht) (half_lt_self ht)
  rw [ratio_two (half_pos ht)] at hh
  have h := finite_supremum (n:=2) le_rfl ht hd hd'
  rw [ratio_two ht] at h
  exact ⟨hh,h.1⟩

end
end Flagship.Containers.Routing.Persistence
