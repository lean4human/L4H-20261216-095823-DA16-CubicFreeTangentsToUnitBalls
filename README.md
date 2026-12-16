# A cubic lower bound for free tangents to unit balls

## Original statement

Is there a constant $b>0$ such that for every sufficiently large $n$, some set of $n$ unit balls in general position has at least $bn^3$ free tangents?

## Source or original work

Agarwal, Aronov, Koltun and Sharir conjectured a cubic lower bound on page 249. The general position hypotheses are theirs, on page 234.

## Definitions and assumptions

A free tangent is an unoriented affine line in real three-space meeting four distinct closed unit balls in one point each and missing all remaining balls. General position means only finitely many common tangent lines for each four balls and no common tangent for any five.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Lines Tangent to Four Unit Balls

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000061

File SHA-256: e86ea495b99d5d6595d41a8bee25a9b41c07e96c3e6174ebcb6a7eb18b489e58

Problem 61, Status/Conjectures, cubic growth

Given a set of $n$ unit-radius balls in
$\R^3$, 
what is the number of
lines that are tangent to four of the balls in the set,
and miss all the others?
(The balls are not necessarily disjoint.)
* Origin: \cite{aaks-laub3-05}.
* Status/Conjectures: Open, conjectured to be $\Omega(n^3)$.
