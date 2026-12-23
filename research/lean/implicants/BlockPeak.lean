import BlockAdaptive
import BlockRate

/-!
# The largest available payoff and the row bound
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

def available (A : Graph V) (b : Finset V → ℝ) (Q : Finset V) :=
  insert (0:ℝ) ((A.filter fun R => R ⊆ Q).image b)

def peak (A : Graph V) (b : Finset V → ℝ) (Q : Finset V) :=
  (available A b Q).max' ⟨0,mem_insert_self ..⟩

theorem peak_nn (A : Graph V) (b : Finset V → ℝ) (Q : Finset V) :
    0 ≤ peak A b Q := le_max' _ _ (mem_insert_self ..)

theorem below (hr : R ∈ A) (hs : R ⊆ W) (b : Finset V → ℝ) :
    b R ≤ peak A b W :=
  le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨R,mem_filter.mpr ⟨hr,hs⟩,rfl⟩))

theorem peak_le (hx : 0 ≤ x) (h : ∀ R ∈ A, R ⊆ W → b R ≤ x) :
    peak A b W ≤ x := by
  have hm := (available A b W).max'_mem ⟨0,mem_insert_self ..⟩
  rcases mem_insert.mp hm with he|ht
  · exact he.le.trans hx
  obtain ⟨R,hr,he⟩ := mem_image.mp ht
  exact he.symm.le.trans (h R (mem_filter.mp hr).1 (mem_filter.mp hr).2)

theorem peak_mono (A : Graph V) (b : Finset V → ℝ) (hs : X ⊆ Y) :
    peak A b X ≤ peak A b Y :=
  peak_le (peak_nn ..) fun _ hr h => below hr (h.trans hs) b

theorem maximum (hp : Valid p) (hq : ∀ v, 0 ≤ q v) (hh : feasible H p q)
    (ha : ready H W A) (hb : ∀ R, 0 ≤ b R) :
    mass A q b ≤ mean W p (peak A b) :=
  domination hp hq hh ha hb ⟨fun _ _ => peak_nn ..,fun _ _ _ hr h => below hr h b⟩

theorem uniform_max (hd : 0 ≤ d) (hd' : d ≤ 1) (hr : ∀ E ∈ H, E.card ≤ k)
    (ha : ready H W A) (hb : ∀ R, 0 ≤ b R) :
    (∑ R ∈ A, (activity d k)^R.card * b R) ≤ mean W (fun _ => d) (peak A b) := by
  simpa only [mass,product,prod_const] using maximum (fun _ => ⟨hd,hd'⟩)
    (fun _ => activity_nn hd hd' k) (uniform hd' hr) ha hb

end
end Flagship.Containers.Routing.Transversal
