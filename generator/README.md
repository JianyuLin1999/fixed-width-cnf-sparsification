# Generating an instance

Run the following commands from the repository root with Python 3.9 or later.

~~~sh
python3 generator/explicit_dimacs.py --width 2 --columns 3 --prime 5 --blocks 2 > toy.cnf
python3 generator/check-explicit.py
python3 generator/check-explicit.py --dimacs
~~~

A variable corresponds to a point in a prime field, with one group of points for each column. A repeated column in a candidate set of distinct points gives a clause. With distinct columns, interpolate their values by a polynomial of degree less than the width. Print the clause when the coefficient of degree one less than the width, represented as an integer from 0 to p−1, is at least floor(p/2). The standalone checker enumerates whole retained graphs as a separate oracle. Its DIMACS mode also parses the printed file and checks both copies. The small examples exercise the exact rule and do not satisfy the asymptotic parameters.

A small explicit prime is recommended for a demonstration. Without --prime the generator searches for the least prime above s^(k+11), where s is the number of columns and k is the width. This choice and the complete output can be very large. No randomness is used. See [the mathematical classifier](../explicit/ExplicitClassifier.lean) for the membership rule, variable numbering, and clause count.
