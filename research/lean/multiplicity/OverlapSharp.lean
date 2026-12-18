import OverlapTrials

/-!
# The sharp exponential cost of permitting overlap in an exact width-two union
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

def prices (t b s : ℕ) : Set ℝ :=
  {L | ∃ n, ∃ C : Fin n → CNF (t*b), Scheme C s ∧ Bounded C L}

theorem upper (hb : 2 < b) (hs : s ≤ t) : (rows t b s:ℝ) ∈ prices t b s := by
  obtain ⟨_,hr⟩ := net_exists hb.le (enough hb hs)
  exact hr.scheme (by omega)

theorem at_least_one (h : L ∈ prices t b s) : 1 ≤ L := by
  obtain ⟨n,C,h,hl⟩ := h
  let w : Pattern t b := fun _ => none
  have hm : read w ∈ covered C := h.exact_cover.symm ▸ legal _
  obtain ⟨i,hi⟩ := hm
  have hh : 0 < load C (read w) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact le_trans (by exact_mod_cast hh : (1:ℝ) ≤ load C (read w)) (hl _)

theorem tradeoff (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) (hr : 2*t ≤ s*b) :
    (∀ L ∈ prices t b s, scale t b s ≤ L) ∧
      ∃ L ∈ prices t b s, L ≤ (t*b+1)*((t:ℝ)+1)*scale t b s + 1 := by
  refine ⟨?_,_,upper hb hs,row_count hb ht hs⟩
  rintro L ⟨_,_,h,hl⟩
  exact h.scale_le hl hb ht hr

theorem small (hb : 2 ≤ b) (hr : s*b ≤ 2*t) :
    (∀ L ∈ prices t b s, 1 ≤ L) ∧ (b:ℝ) ∈ prices t b s :=
  ⟨fun _ h => at_least_one h, low_saving hb hr⟩

theorem separation (t : ℕ) :
    IsLeast (prices t 4 t) ((2:ℝ)^t) ∧
      ∀ s, 1 ∈ prices t 4 s → s*2 ≤ t := by
  have h := exact_endpoint (b:=2) (by decide) t
  refine ⟨by simpa [prices] using! h,?_⟩
  rintro s ⟨n,C,h,hl⟩
  have hh := h.disjoint (by decide) hl
  omega

end
end Flagship.Binary.Multiplicity
