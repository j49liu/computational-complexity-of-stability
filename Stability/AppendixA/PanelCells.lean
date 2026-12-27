import Stability.AppendixA.PanelGraph

/-! The input, output and scratch stacks during display preparation. -/
namespace Stability.Panel
open Logical Unary


open Logical.Slot Logical.Cmd
variable {m : ℕ} {H : Type}

def bundle (m : ℕ) (u : List Bit) : Fin (m+1) → List Bit := fun i => if i = 0 then u else [none]

def mem (m : ℕ) (H : Type) (u v w : List Bit) : Memory m H :=
  (Logical.pack false (bundle m u) (bundle m v) w,[])

def ticks (n : ℕ) := List.replicate n tick
def header (x : ℕ) := ticks x ++ [none]
def pair (x j : ℕ) := ticks j ++ none :: (ticks j ++ none :: header x)

theorem header_eq (x : ℕ) : word (unary x) = header x := by
  simp [word,unary,header,ticks,tick]

theorem data_eq (m x : ℕ) : data (ports m) (input m x) = bundle m (header x) := by
  funext i
  simp [data,input,ports,bundle,header_eq]

theorem blank_eq (m : ℕ) : (blank : Fin (m+1) → List Bit) = bundle m [none] := by
  funext i
  simp [blank,bundle]

theorem visible_eq (m : ℕ) (H : Type) (x j : ℕ) :
    visible m H x j = mem m H (header x) (header j) [] := by
  rw [visible,data_eq,data_eq,mem]

theorem start_eq (m : ℕ) (H : Type) (x : ℕ) :
    start m H x = mem m H (header x) [none] [] := by
  rw [start,initial,data_eq,blank_eq,mem]

variable (a : Bit) (u v w : List Bit)

theorem bundle_put : put (bundle m u) 0 a = bundle m (a::u) := by
  funext i
  by_cases h : i = 0
  · simp [h,bundle]
  simp [h,bundle]

theorem push_x : Acts (push (bank false 0) a) (mem m H u v w) (mem m H (a::u) v w) := by
  simp only [mem,Acts,← Algorithm.pack_put,bundle_put]

theorem push_y : Acts (push (bank true 0) a) (mem m H u v w) (mem m H u (a::v) w) := by
  have h := Algorithm.pack_put true (bundle m v) (bundle m u) w 0 a
  rw [bundle_put] at h
  simpa only [mem,Acts,show true = !false from rfl,pack_flip] using
    congrArg (fun z => (z,([] : List H))) h

theorem push_temp : Acts (push temp a) (mem m H u v w) (mem m H u v (a::w)) := by
  exact Prod.ext (by
    funext i
    cases i <;> simp [mem,Logical.pack]) rfl


end Stability.Panel

