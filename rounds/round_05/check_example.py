def block_lengths(fees):
    lengths = []
    days = 1
    for fee in fees:
        if fee < days:
            lengths.append(days)
            days = 1
        else:
            days += 1
    return lengths + [days]


for fees in ([7, 0, 7, 0, 7, 0], [7, 7, 7, 0, 0, 0]):
    lengths = block_lengths(fees)
    print(lengths, sum(length ** 2 for length in lengths))
