/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Aesop
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Contrapose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto

/-! # Tactics used by the single-hypergraph spectrum development

This module collects the elementary proof automation used throughout the
development. Mathematical definitions and theorems belong in the explicit
imports of each mathematical module.
-/
