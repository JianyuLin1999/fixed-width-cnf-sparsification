import SixFork

/-!
# Four targets separating small payments at the last point
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

def lastTarget (e f l : Fin 4) : Word := if l = f then {e} else {l,f}

theorem Sites.present {B : Finset Word} {d e f g : Fin 4} (s : Sites B d e f g)
    (l : Fin 4) : lastTarget e f l ∉ B := by
  rcases s.all l with h|h|h|h
  · simpa [lastTarget,h,s.df] using s.across
  · simpa [lastTarget,h,s.ef] using s.joint
  · simpa [lastTarget,h] using s.first
  · simpa [lastTarget,h,s.fg.symm,pair_comm g f] using s.last

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem separates (h₀ : ∅ ∈ lost P M o)
    (v : a.Fork P M k o e f g X) (hu : rel M o q = anti {f})
    (hr : a.row P R) (ht : R.card ≤ 4) (hq : q ∈ R) (hd : Disjoint X R)
    (l : Fin 4) (hp : rel M o p = lastTarget e f l) : p ∉ R := by
  intro hm
  have eq (i) (hi : i ∈ P ∩ X) (he : rel M o i = lastTarget e f l) : False := by
    have t : i = p := b.unique_rel o (mem_inter.mp hi).1 (hr.sub.1 hm) (he.trans hp.symm)
    subst p
    exact disjoint_left.mp hd (mem_inter.mp hi).2 hm
  by_cases hf : l = f
  · obtain ⟨i,hi,he⟩ := v.first
    exact eq i hi (by simp [lastTarget,hf,he])
  simp only [lastTarget,if_neg hf] at hp
  refine b.no_long h₀ hr ht hq hm (d:=l) (by simp [hu,hf]) (by simp [hp]) ?_
  intro m hh
  by_contra hn
  simp [hu,hp,hn] at hh

end Outside

/-! ## Four mutually exclusive payments beside the small traces -/

def punctured (X : Finset I) (q : I) (R : Finset I) :=
  R.card ≤ 4 ∧ q ∈ R ∧ Disjoint X R

theorem excluding_point (hi : i ∈ P) : a.amt P (fun R => i ∉ R) = a.z P := by
  apply add_left_cancel (a:=a.β P)
  rw [a.total,a.total_omitted hi,amt,amt,a.plus]
  refine a.agree fun R _ => ?_
  by_cases h : i ∈ R <;> simp [h]

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem little (s : Sites (lost P M o) d e f g) (h₀ : ∅ ∈ lost P M o)
    (v : a.Fork P M k o e f g X) (hu : rel M o q = anti {f}) :
    a.amt P (punctured X q) < 1/2 := by
  obtain ⟨i,hi,hi'⟩ := not_lost s.base
  let D := region P M (word M i)
  choose t ht ht' using fun l => not_lost (s.present l)
  have h₁ (l) : t l ∈ P ∧ t l ∉ D l := by
    refine ⟨ht l,?_⟩
    unfold D
    rw [match_bit (ht l) o,ht',hi']
    by_cases h : l = f <;> simp [lastTarget,h,s.ef.symm]
  have h₂ (l m) (hl : l ≠ f) (hn : l ≠ m) : t l ∈ D m := by
    unfold D
    rw [match_bit (ht l) o,ht',hi']
    simp [lastTarget,hl,hn.symm]
  have h : 4 + a.amt P (punctured X q) ≤ a.amt P (fun R => i ∉ R) := by
    refine a.payments D t (b.region_row _) h₁ ?_ _ ?_ _ ?_ ?_
    · intro R _ l m hl hm
      by_contra! hn
      by_cases h : l = f
      · subst l
        exact disjoint_left.mp hl.1 (h₂ m _ hn.symm hn.symm) hm.2
      exact disjoint_left.mp hm.1 (h₂ l _ h hn) hl.2
    · exact fun R _ l hp => disjoint_left.mp hp.1 (Axes.locate hi l)
    · intro R hr ht him
      obtain ⟨l,he⟩ := b.together (o:=o) hr ht.1 him ht.2.1
      simp [hi',hu] at he
    · exact fun R hr ht l h => b.separates h₀ v hu hr ht.1 ht.2.1 ht.2.2 l (ht' l) h.2
  rw [a.excluding_point hi] at h
  linarith only [h,b.wide.price]

end Outside

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
